/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# Multi-Threaded Operational Semantics Regression Tests (`Arm64.Testing.Regression.MtSemantics`)

- **Layer / Role**: Untrusted semantics regression tests (`Role::Test`, `0` TCB edits).
- **Coverage**:
  1. Page-straddling partial-fault 4-byte `put_user` fails closed in both `MtCloneStep` (`setPtid`)
     and `MtExitThreadStep` (`clearChildTid` when another thread is live), while last-thread
     `SYS_exit` skips `put_user` (`mm_users == 1`) and exits cleanly.
  2. `MtCloneStep` with `CLONE_PARENT_SETTID` and unmapped `ptid = 0` permits `-EAGAIN`/`-ENOMEM`
     or succeeds (spawning the child with memory unchanged, never returning `-EFAULT`), matching
     Linux `kernel/fork.c:2796-2797`.
  3. Last-thread `SYS_exit` from a non-leader thread sets `groupExit` to that thread's code
     (matching Linux `7.3` `kernel/exit.c:884-890` `synchronize_group_exit`).
  4. Cross-thread `ExclMonitor` invalidation is range-sensitive: a disjoint store preserves a
     sibling thread's `ExclMonitor` (allowing `STXR` to commit with `W0 = 0`), whereas a modifying
     store overlapping the reserved range clears it (forcing `STXR` to fail with `W0 = 1`).
  5. `ICacheState` preservation across `MtState.toThreadSingle`, `MtState.applyThreadSingle`, and
     `MtStepU`: non-synced `.dirty` entries survive normal `MtStepU` execution (never silently
     resetting to `.synced`), unsynced RX fetches fail closed via `MtStep.halt_unmapped`, and the
     full `DC CVAU` → `DSB ISH` → `IC IVAU` → `DSB ISH` → `ISB` sequence advances `shared.icache`
     monotonically across `MtStepU` until execution succeeds.
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.MtSemantics

open Arm64
open Arm64.Process

/-- Single RW page `[0x10000, 0x11000)`; `0x11000` is unmapped. -/
@[expose] public def oneRwPageMem : Memory :=
  Mem.mapZero Mem.empty 0x10000#64 0x1000

/-- Two disjoint RW pages: `[0x10000, 0x11000)` and `[0x20000, 0x21000)`. -/
@[expose] public def twoRwPagesMem : Memory :=
  Mem.mapZero oneRwPageMem 0x20000#64 0x1000

private theorem valid_straddle_false :
    validUserWrite4Addr oneRwPageMem 0x10ffe#64 = false := by
  decide

private theorem partial_straddle_true :
    partialUserWrite4Addr oneRwPageMem 0x10ffe#64 = true := by
  decide

private theorem valid_null_false :
    validUserWrite4Addr oneRwPageMem 0#64 = false := by
  decide

private theorem partial_null_false :
    partialUserWrite4Addr oneRwPageMem 0#64 = false := by
  decide

/-- 1a. `MtCloneStep` with `CLONE_PARENT_SETTID` pointing to a page-straddling partial-fault
    address (`0x10ffe`) has a fail-closed `.Exception` transition (never returning `-EFAULT`
    with claimed untouched memory). -/
public theorem clone_straddling_ptid_fails_closed :
    let flags := CLONE_THREAD_REQUIRED ||| CLONE_PARENT_SETTID
    let ts : ThreadState := {
      regs := (RegFile.empty.write 0#5 flags).write 2#5 0x10ffe#64
      pc := 0x400000#64
    }
    let ms : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if t == mainTid then some ts else none
    }
    ∃ ms', MtCloneStep ms mainTid ts ms' ∧
      ms'.shared.groupExit = some (.Exception "unmodeled partial-fault 4-byte user write") := by
  dsimp only
  let flags := CLONE_THREAD_REQUIRED ||| CLONE_PARENT_SETTID
  let ts : ThreadState := {
    regs := (RegFile.empty.write 0#5 flags).write 2#5 0x10ffe#64
    pc := 0x400000#64
  }
  let ms : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t => if t == mainTid then some ts else none
  }
  refine ⟨ms.applyThreadSingle mainTid ts
    ((ms.toThreadSingle ts).setStatus (.Exception "unmodeled partial-fault 4-byte user write")) none false,
    ?_, rfl⟩
  unfold MtCloneStep
  refine ⟨ts.sve, rfl, rfl, Or.inr ⟨2, by decide, by decide, by decide, ?_, rfl⟩⟩
  intro ts' h; simp [mainTid] at h

/-- 1b. `MtCloneStep` with `CLONE_PARENT_SETTID` pointing to an unmapped (non-partial-fault)
    address (`0`) permits `-EAGAIN`, `-ENOMEM`, or normal thread creation returning `childTid`
    with shared memory unchanged (never returning `-EFAULT`, matching Linux `kernel/fork.c:2796-2797`
    where `kernel_clone` ignores `put_user`'s return value). -/
public theorem clone_null_ptid_allows_eagain_enomem_and_success :
    let flags := CLONE_THREAD_REQUIRED ||| CLONE_PARENT_SETTID
    let ts : ThreadState := {
      regs := (RegFile.empty.write 0#5 flags).write 2#5 0#64
      pc := 0x400000#64
    }
    let ms : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if t == mainTid then some ts else none
    }
    (∃ ms', MtCloneStep ms mainTid ts ms' ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some (-EAGAIN)) ∧
    (∃ ms', MtCloneStep ms mainTid ts ms' ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some (-ENOMEM)) ∧
    (∃ ms', MtCloneStep ms mainTid ts ms' ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some 42#64 ∧
      (ms'.threads 42).map (fun t => t.regs.read 0#5) = some 0#64 ∧
      ms'.shared.mem = oneRwPageMem) ∧
    (∀ ms', MtCloneStep ms mainTid ts ms' →
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) ≠ some EFAULT_RET) := by
  dsimp only
  let flags := CLONE_THREAD_REQUIRED ||| CLONE_PARENT_SETTID
  let ts : ThreadState := {
    regs := (RegFile.empty.write 0#5 flags).write 2#5 0#64
    pc := 0x400000#64
  }
  let ms : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t => if t == mainTid then some ts else none
  }
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨ms.setThread mainTid { ts with regs := ts.regs.write 0#5 (-EAGAIN), pc := ts.pc + 4#64, exclMon := none, sve := ts.sve }, ?_, ?_⟩
    · unfold MtCloneStep; exact ⟨ts.sve, rfl, rfl, Or.inl ⟨-EAGAIN, Or.inl rfl, rfl⟩⟩
    · simp [MtState.setThread, RegFile.read, RegFile.write]
  · refine ⟨ms.setThread mainTid { ts with regs := ts.regs.write 0#5 (-ENOMEM), pc := ts.pc + 4#64, exclMon := none, sve := ts.sve }, ?_, ?_⟩
    · unfold MtCloneStep; exact ⟨ts.sve, rfl, rfl, Or.inl ⟨-ENOMEM, Or.inr rfl, rfl⟩⟩
    · simp [MtState.setThread, RegFile.read, RegFile.write]
  · let parentTs : ThreadState := {
      ts with regs := ts.regs.write 0#5 42#64, pc := ts.pc + 4#64, exclMon := none, sve := ts.sve
    }
    let childTs : ThreadState := {
      ts with
      regs := ts.regs.write 0#5 0#64
      pc := ts.pc + 4#64
      exclFails := []
      sve := ts.sve
      exclMon := none
      status := .Running
      sigAltStack := {}
      sigPending := 0#64
      clearChildTid := none
      futexWait := none
    }
    let ms' : MtState := {
      shared := ms.shared
      threads := fun t => if t == 42 then some childTs else if t == mainTid then some parentTs else ms.threads t
    }
    refine ⟨ms', ?_, ?_, ?_, rfl⟩
    · unfold MtCloneStep
      refine ⟨ts.sve, rfl, rfl, Or.inr ⟨42, by decide, by decide, by decide, ?_, [], ts.sve, rfl, rfl, rfl⟩⟩
      intro ts' h; simp [mainTid] at h
    · simp [ms', parentTs, mainTid, RegFile.read, RegFile.write]
    · simp [ms', childTs, RegFile.read, RegFile.write]
  · intro ms' h
    unfold MtCloneStep at h
    rcases h with ⟨sveParent', _, _, hbranch⟩
    rcases hbranch with ⟨err, herr, rfl⟩ | ⟨childTid, _, hneMain, hlt, _, _, _, _, _, rfl⟩
    · rcases herr with rfl | rfl <;>
        (simp only [MtState.setThread, mainTid, beq_self_eq_true, ↓reduceIte,
          Option.map_some, RegFile.read, RegFile.write]; decide)
    · have hne1 : (mainTid == childTid) = false := beq_eq_false_iff_ne.mpr (Ne.symm hneMain)
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Option.map_some, RegFile.read, RegFile.write]
      intro heq
      have hnat := congrArg (fun o => o.map BitVec.toNat) heq
      simp only [Option.map_some, BitVec.toNat_ofNat,
        show EFAULT_RET.toNat = 18446744073709551602 by decide] at hnat
      have hmod : childTid % 2 ^ 64 = childTid := Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
      rw [hmod] at hnat
      injection hnat with hval
      exact Nat.ne_of_lt (Nat.lt_trans hlt (by decide : Arm64.Process.PID_MAX_LIMIT < 18446744073709551602)) hval

/-- 2b. When the group leader (`mainTid = 1`) has already exited via `SYS_exit(11)` and a worker
    thread (`tid = 2`) is the last live thread calling `SYS_exit(22)`, `MtExitThreadStep` sets
    `groupExit := some (.Exited 22#64)` (matching Linux `7.3` `kernel/exit.c:884-890`
    `synchronize_group_exit`, which records `group_exit_code` when `quick_threads` reaches `0`). -/
public theorem exit_last_nonleader_uses_last_thread_code :
    let tsMain : ThreadState := { status := .Exited 11#64 }
    let tsWorker : ThreadState := { regs := RegFile.empty.write 0#5 22#64, status := .Running }
    let ms : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if t == mainTid then some tsMain else if t == 2 then some tsWorker else none
    }
    ∀ ms', MtExitThreadStep ms 2 tsWorker ms' →
      ms'.shared.groupExit = some (.Exited 22#64) := by
  dsimp only
  let tsMain : ThreadState := { status := .Exited 11#64 }
  let tsWorker : ThreadState := { regs := RegFile.empty.write 0#5 22#64, status := .Running }
  let ms : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t => if t == mainTid then some tsMain else if t == 2 then some tsWorker else none
  }
  intro ms' h
  unfold MtExitThreadStep at h
  rcases h with ⟨isLast, sve', _, _, hisLast, hms'⟩
  have hLast : ms.noOtherLiveThreads 2 := by
    intro t ts hne ht
    dsimp only [ms] at ht
    split at ht
    · injection ht with heq; subst heq; decide
    · split at ht
      · rename_i ht2; exact absurd (beq_iff_eq.mp ht2) hne
      · cases ht
  have hisT : isLast = true := hisLast.mpr hLast
  subst hisT
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
  rw [hms']; rfl

/-- 2. `MtExitThreadStep` with a page-straddling `clearChildTid` fails closed when another thread
    is live (`mm_users > 1`), but exits cleanly when the caller is the last live thread. -/
public theorem exit_straddling_ctid_fails_closed_when_sibling_live :
    let ts1 : ThreadState := { clearChildTid := some 0x10ffe#64 }
    let ts2 : ThreadState := {}
    let msMulti : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
    }
    let msSingle : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if t == 1 then some ts1 else none
    }
    (∀ ms', MtExitThreadStep msMulti 1 ts1 ms' →
      ms'.shared.groupExit = some (.Exception "unmodeled partial-fault 4-byte user write")) ∧
    (∀ ms', MtExitThreadStep msSingle 1 ts1 ms' →
      ms'.shared.groupExit = some (.Exited 0#64)) := by
  dsimp only
  let ts1 : ThreadState := { clearChildTid := some 0x10ffe#64 }
  let ts2 : ThreadState := {}
  let msMulti : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
  }
  let msSingle : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t => if t == 1 then some ts1 else none
  }
  constructor
  · intro ms' h
    unfold MtExitThreadStep at h
    rcases h with ⟨isLast, sve', _, _, hisLast, hms'⟩
    have hnotLast : ¬msMulti.noOtherLiveThreads 1 := by
      intro hno
      exact hno 2 ts2 (by decide) rfl rfl
    have hisF : isLast = false := by
      cases isLast with
      | false => rfl
      | true => exact False.elim (hnotLast (hisLast.mp rfl))
    subst hisF
    simp only [valid_straddle_false, partial_straddle_true, Bool.not_false,
      Bool.and_self, ↓reduceIte] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtExitThreadStep at h
    rcases h with ⟨isLast, sve', _, _, hisLast, hms'⟩
    have hLast : msSingle.noOtherLiveThreads 1 := by
      intro t ts hne ht
      simp [msSingle, hne] at ht
    have hisT : isLast = true := hisLast.mpr hLast
    subst hisT
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
    rw [hms']; rfl

/-- 3. Disjoint-range store preserves sibling `ExclMonitor` (so `STXR` can commit with `W0 = 0`),
    whereas a modifying store overlapping the reserved range clears it (forcing `STXR` `W0 = 1`). -/
public theorem disjoint_store_preserves_monitor_and_overlapping_clears :
    let addrA : BitVec 64 := 0x10000#64
    let addrB : BitVec 64 := 0x20000#64
    let t1 : ThreadState := {
      regs := (RegFile.empty.write 1#5 addrA).write 2#5 0x42#64
      exclMon := some ⟨addrA, 4⟩
      exclFails := [false]
    }
    let t2Disjoint : ThreadState := {
      regs := (RegFile.empty.write 1#5 addrB).write 2#5 0x99#64
    }
    let t2Overlap : ThreadState := {
      regs := (RegFile.empty.write 1#5 addrA).write 2#5 0x99#64
    }
    let strInst : Instr := .str .W32 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
    let stxrInst : Instr := .stxr .W32 false (.gpr 0#5) (.gpr 1#5) (.gpr 2#5)
    let msDisjoint : MtState := {
      shared := { mem := twoRwPagesMem }
      threads := fun t => if t == 1 then some t1 else if t == 2 then some t2Disjoint else none
    }
    let msOverlap : MtState := {
      shared := { mem := twoRwPagesMem }
      threads := fun t => if t == 1 then some t1 else if t == 2 then some t2Overlap else none
    }
    let msAfterDisjoint := execThreadPure msDisjoint 2 t2Disjoint strInst
    let msAfterOverlap  := execThreadPure msOverlap 2 t2Overlap strInst
    ((msAfterDisjoint.threads 1).bind (·.exclMon) = some ⟨addrA, 4⟩) ∧
    ((msAfterDisjoint.threads 1).bind (fun t1' =>
      ((execThreadPure msAfterDisjoint 1 t1' stxrInst).threads 1).map (fun t => t.regs.read 0#5)) = some 0#64) ∧
    ((msAfterOverlap.threads 1).bind (·.exclMon) = none) ∧
    ((msAfterOverlap.threads 1).bind (fun t1' =>
      ((execThreadPure msAfterOverlap 1 t1' stxrInst).threads 1).map (fun t => t.regs.read 0#5)) = some 1#64) := by
  decide

private theorem not_mtStepReaches_of_self_step {prog : Program} {done : MtState → Prop}
    {ms : MtState} (hnd : ¬ done ms) (hself : MtStepU prog ms ms) :
    ¬ MtStepReaches prog done ms := by
  intro h
  induction h with
  | here hdone => exact hnd hdone
  | step _ _ _ ih => exact ih _ hself hnd hself

/-- 4. Deadlocking `FUTEX_WAIT` cannot be proved terminating via `MtStepReaches`:
    `MtStep.futex_deadlock_stutter` provides a self-loop whenever all threads are blocked in
    `FUTEX_WAIT`, so forced `futex_spurious_wake` cannot prove termination of deadlocks. -/
theorem mt_futex_deadlock_not_reaches :
    let uaddr : BitVec 64 := 0x10000#64
    let tsBlocked : ThreadState := { status := .Running, futexWait := some uaddr }
    let msBlocked : MtState := {
      shared := {}
      threads := fun t => if t == mainTid then some tsBlocked else none
    }
    ¬ MtStepReaches Program.pureMem (fun ms => ms.procStatus ≠ .Running) msBlocked := by
  intro uaddr tsBlocked msBlocked
  have hrun : msBlocked.procStatus = .Running := by
    unfold MtState.procStatus
    simp only [msBlocked]
  have hself : MtStepU Program.pureMem msBlocked msBlocked := by
    refine ⟨mainTid, MtStep.futex_deadlock_stutter (ts := tsBlocked) (uaddr := uaddr)
      rfl (by simp [msBlocked]) rfl rfl ?_ ?_⟩
    · intro t ts' ht
      dsimp only [msBlocked] at ht
      split at ht
      · injection ht with heq; subst heq; rfl
      · cases ht
    · intro _ t ts' ht
      dsimp only [msBlocked] at ht
      split at ht
      · injection ht with heq; subst heq; simp [hasDeliverableSig, deliverableStdSigs, tsBlocked, msBlocked]
      · cases ht
  exact not_mtStepReaches_of_self_step (by simp [hrun]) hself

/-- 5. `MtCloneStep` when all PIDs `< PID_MAX_LIMIT` are live permits only `-EAGAIN` and `-ENOMEM`,
    and when an exited non-leader TID is free, `MtCloneStep` may reuse it while never reusing an
    already-live TID, `0`, `mainTid`, or `≥ PID_MAX_LIMIT`. -/
theorem mtCloneStep_pid_exhausted_allows_eagain_and_enomem :
    let ts : ThreadState := {
      regs := RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED
    }
    let msFull : MtState := {
      shared := {}
      threads := fun t => if decide (0 < t ∧ t < Arm64.Process.PID_MAX_LIMIT) then some ts else none
    }
    (∃ ms', MtCloneStep msFull mainTid ts ms' ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some (-EAGAIN)) ∧
    (∃ ms', MtCloneStep msFull mainTid ts ms' ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some (-ENOMEM)) ∧
    (∀ ms', MtCloneStep msFull mainTid ts ms' →
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some (-EAGAIN) ∨
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some (-ENOMEM)) := by
  intro ts msFull
  refine ⟨⟨msFull.setThread mainTid { ts with regs := ts.regs.write 0#5 (-EAGAIN), pc := ts.pc + 4#64, exclMon := none }, ?_, by decide⟩,
          ⟨msFull.setThread mainTid { ts with regs := ts.regs.write 0#5 (-ENOMEM), pc := ts.pc + 4#64, exclMon := none }, ?_, by decide⟩, ?_⟩
  · unfold MtCloneStep
    rw [ite_eq_right (by decide)]
    exact ⟨ts.sve, rfl, rfl, Or.inl ⟨-EAGAIN, Or.inl rfl, rfl⟩⟩
  · unfold MtCloneStep
    rw [ite_eq_right (by decide)]
    exact ⟨ts.sve, rfl, rfl, Or.inl ⟨-ENOMEM, Or.inr rfl, rfl⟩⟩
  · intro ms' h
    unfold MtCloneStep at h
    rw [ite_eq_right (by decide)] at h
    rcases h with ⟨sveParent', _, _, ⟨err, herr, rfl⟩ | ⟨childTid, hne0, _, hlt, hfree, _⟩⟩
    · rcases herr with rfl | rfl
      · exact Or.inl (by simp [MtState.setThread, RegFile.read, RegFile.write])
      · exact Or.inr (by simp [MtState.setThread, RegFile.read, RegFile.write])
    · exfalso
      have hpos : 0 < childTid := Nat.pos_of_ne_zero hne0
      exact hfree ts (by simp [msFull, hpos, hlt]) rfl

/-- 5b. `MtCloneStep` allows reusing an exited non-leader TID (e.g., `7`), and never spawns onto
    an already-live TID (`3`), `0`, `mainTid`, or `≥ PID_MAX_LIMIT`. -/
public theorem mtCloneStep_existential_reuse_and_exclusivity :
    let ts : ThreadState := { regs := RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED }
    let tsLive : ThreadState := { status := .Running }
    let tsExited : ThreadState := { status := .Exited 0#64 }
    let ms : MtState := {
      shared := {}
      threads := fun t =>
        if t == mainTid then some ts
        else if t == 3 then some tsLive
        else if t == 7 then some tsExited
        else none
    }
    (∃ ms', MtCloneStep ms mainTid ts ms' ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) = some 7#64 ∧
      (ms'.threads 7).map (·.status) = some .Running) ∧
    (∀ ms', MtCloneStep ms mainTid ts ms' →
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) ≠ some 0#64 ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) ≠ some 1#64 ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) ≠ some 3#64 ∧
      (ms'.threads mainTid).map (fun t => t.regs.read 0#5) ≠ some (BitVec.ofNat 64 PID_MAX_LIMIT)) := by
  dsimp only
  let ts : ThreadState := { regs := RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED }
  let tsLive : ThreadState := { status := .Running }
  let tsExited : ThreadState := { status := .Exited 0#64 }
  let ms : MtState := {
    shared := {}
    threads := fun t =>
      if t == mainTid then some ts
      else if t == 3 then some tsLive
      else if t == 7 then some tsExited
      else none
  }
  constructor
  · let parentTs : ThreadState := {
      ts with regs := ts.regs.write 0#5 7#64, pc := ts.pc + 4#64, exclMon := none, sve := ts.sve
    }
    let childTs : ThreadState := {
      ts with
      regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64, exclFails := [], sve := ts.sve,
      exclMon := none, status := .Running, sigAltStack := {}, sigPending := 0#64,
      clearChildTid := none, futexWait := none
    }
    refine ⟨{ shared := ms.shared, threads := fun t => if t == 7 then some childTs else if t == mainTid then some parentTs else ms.threads t },
      ?_, by simp [parentTs, mainTid, RegFile.read, RegFile.write], by simp [childTs]⟩
    unfold MtCloneStep
    rw [ite_eq_right (by decide)]
    refine ⟨ts.sve, rfl, rfl, Or.inr ⟨7, by decide, by decide, by decide, ?_, [], ts.sve, rfl, rfl, rfl⟩⟩
    intro ts' h; simp [mainTid] at h; subst h; decide
  · intro ms' h
    unfold MtCloneStep at h
    rw [ite_eq_right (by decide)] at h
    rcases h with ⟨sveParent', _, _, ⟨err, herr, rfl⟩ | ⟨childTid, hne0, hneMain, hlt, hfree, _, _, _, _, rfl⟩⟩
    · rcases herr with rfl | rfl <;>
        refine ⟨by simp [MtState.setThread, RegFile.read, RegFile.write]; decide,
                by simp [MtState.setThread, RegFile.read, RegFile.write]; decide,
                by simp [MtState.setThread, RegFile.read, RegFile.write]; decide,
                by simp [MtState.setThread, RegFile.read, RegFile.write]; decide⟩
    · have hne1 : (mainTid == childTid) = false := beq_eq_false_iff_ne.mpr (Ne.symm hneMain)
      have hne3 : childTid ≠ 3 := fun heq => by subst heq; exact hfree tsLive rfl rfl
      have hmod : childTid % 2 ^ 64 = childTid := Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Option.map_some, RegFile.read, RegFile.write]
      have hne_bv : ∀ k : Nat, k < 2 ^ 64 → childTid ≠ k →
          some (BitVec.ofNat 64 childTid) ≠ some (BitVec.ofNat 64 k) := by
        intro k hk hnek heq
        have hnat := congrArg (fun o => o.map BitVec.toNat) heq
        simp only [Option.map_some, BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt hk] at hnat
        exact hnek (Option.some.inj hnat)
      refine ⟨hne_bv 0 (by decide) hne0, hne_bv 1 (by decide) hneMain, hne_bv 3 (by decide) hne3,
              hne_bv Arm64.Process.PID_MAX_LIMIT (by decide) (Nat.ne_of_lt hlt)⟩

@[expose] public def nopWord : BitVec 32 := 0xd503201f#32
@[expose] public def dcCvauX10Word : BitVec 32 := 0xd50b7b2a#32
@[expose] public def dsbIshWord : BitVec 32 := 0xd5033b9f#32
@[expose] public def icIvauX10Word : BitVec 32 := 0xd50b752a#32
@[expose] public def isbWord : BitVec 32 := 0xd5033fdf#32

/-- Map `bs` as executable (`Perm.rx`) starting at `base` on top of `m`. -/
@[expose] public def mapRxBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    let idx := (a - base).toNat
    if h : idx < bs.length then
      some (some (Perm.rx, VmMeta.defaultMeta), bs[idx]'h)
    else
      m.cells a⟩

/-- Memory with a synced RX driver page at `0x400000` containing
    `NOP; DC CVAU X10; DSB ISH; IC IVAU X10; DSB ISH; ISB` and an RX target JIT page at `0x10000`
    containing `NOP`. -/
@[expose] public def icacheTestMem : Memory :=
  let m0 := mapRxBytes Mem.empty 0x400000#64
    (leBytes32 nopWord ++ leBytes32 dcCvauX10Word ++ leBytes32 dsbIshWord ++
     leBytes32 icIvauX10Word ++ leBytes32 dsbIshWord ++ leBytes32 isbWord)
  mapRxBytes m0 0x10000#64 (leBytes32 nopWord ++ List.replicate 60 0#8)

/-- I-cache map where `[0x10000, 0x10040)` is `.dirty` and all other addresses are `.synced`. -/
@[expose] public def dirtyJitIcache : BitVec 64 → ICacheState :=
  fun a => if (a - 0x10000#64).toNat < 64 then .dirty else .synced

/-- 6a. `MtState.toThreadSingle` and `MtState.applyThreadSingle` preserve arbitrary `ICacheState`
    without silently dropping back to `.synced`. -/
public theorem mtState_icache_roundtrip_preserved (ic : BitVec 64 → ICacheState) (a : BitVec 64) :
    let ts : ThreadState := { pc := 0x400000#64 }
    let ms : MtState := {
      shared := { mem := icacheTestMem, icache := ic }
      threads := fun t => if t == mainTid then some ts else none
    }
    let s := ms.toThreadSingle ts
    let ms' := ms.applyThreadSingle mainTid ts s none false
    s.icache a = ic a ∧ ms'.shared.icache a = ic a :=
  ⟨rfl, rfl⟩

/-- 6b. Executing a synced `NOP` via `MtStepU` preserves `.dirty` `ICacheState` on the JIT page
    (regression guard against silently resetting `icache` to `.synced`). -/
public theorem mtStepU_preserves_dirty_icache :
    let ts : ThreadState := { pc := 0x400000#64 }
    let ms : MtState := {
      shared := { mem := icacheTestMem, icache := dirtyJitIcache }
      threads := fun t => if t == mainTid then some ts else none
    }
    ∃ ms', MtStepU Program.pureMem ms ms' ∧
      ms'.shared.icache 0x10000#64 = .dirty ∧
      (ms'.threads mainTid).map (·.pc) = some 0x400004#64 := by
  dsimp only
  let ts : ThreadState := { pc := 0x400000#64 }
  let ms : MtState := {
    shared := { mem := icacheTestMem, icache := dirtyJitIcache }
    threads := fun t => if t == mainTid then some ts else none
  }
  refine ⟨execThreadPure ms mainTid ts .nop, ?_, ?_, ?_⟩
  · refine ⟨mainTid, MtStep.exec rfl rfl rfl rfl ?_ (by decide) rfl⟩
    decide
  · decide
  · decide

/-- 6c. Attempting to fetch/execute an RX instruction at `0x10000` while `shared.icache` is
    `.dirty` fails closed in `MtStepU`: every `MtStepU` transition halts the process rather than
    executing the unsynced instruction. -/
public theorem mtStepU_dirty_rx_fetch_fails_closed :
    let ts : ThreadState := { pc := 0x10000#64 }
    let ms : MtState := {
      shared := { mem := icacheTestMem, icache := dirtyJitIcache }
      threads := fun t => if t == mainTid then some ts else none
    }
    (∃ ms', MtStepU Program.pureMem ms ms' ∧ ms'.shared.groupExit = some .Halted) ∧
    (∀ ms', MtStepU Program.pureMem ms ms' → ms'.shared.groupExit = some .Halted) := by
  dsimp only
  let ts : ThreadState := { pc := 0x10000#64 }
  let ms : MtState := {
    shared := { mem := icacheTestMem, icache := dirtyJitIcache }
    threads := fun t => if t == mainTid then some ts else none
  }
  have hfetchNone : Program.pureMem.fetchState (ms.toThreadSingle ts) = none := by decide
  have htidEq : ∀ {tid : Tid} {ts' : ThreadState}, ms.threads tid = some ts' → tid = mainTid ∧ ts' = ts := by
    intro tid ts' htid
    dsimp only [ms] at htid
    by_cases h : tid = mainTid
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at htid
      exact ⟨rfl, htid.symm⟩
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at htid
  constructor
  · refine ⟨ms.applyThreadSingle mainTid ts { ms.toThreadSingle ts with status := .Halted } none false,
      ⟨mainTid, MtStep.halt_unmapped rfl rfl rfl rfl (fun _ h => absurd h (Nat.lt_irrefl 0)) hfetchNone⟩, rfl⟩
  · intro ms' ⟨tid, hstep⟩
    cases hstep with
    | exec _ htid _ _ hf _ _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      rw [hfetchNone] at hf; cases hf
    | exec_svc _ htid _ _ hf _ _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      rw [hfetchNone] at hf; cases hf
    | exec_svc_movprfx _ htid _ _ hf _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      rw [hfetchNone] at hf; cases hf
    | halt_unmapped _ _ _ _ _ _ => rfl
    | deliver_sig _ _ htid _ _ _ hsig _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      simp [isDeliverableSig, deliverableStdSigs, ts] at hsig
    | exec_rt_sigreturn_trampoline _ _ htid _ _ hdepth _ _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      cases hdepth
    | futex_signal_wake _ _ htid _ hwait _ _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      cases hwait
    | futex_spurious_wake _ htid _ hwait _ _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      cases hwait
    | futex_deadlock_stutter _ htid _ hwait _ _ =>
      obtain ⟨rfl, rfl⟩ := htidEq htid
      cases hwait

/-- 6d. Running the full AArch64 cache-maintenance sequence
    (`DC CVAU` → `DSB ISH` → `IC IVAU` → `DSB ISH` → `ISB`) across 5 `MtStepU` transitions
    advances `shared.icache 0x10000#64` monotonically from `.dirty` to `.synced`. -/
public theorem mtStepU_icache_maintenance_reaches_synced :
    let ts0 : ThreadState := {
      regs := RegFile.empty.write 10#5 0x10000#64
      pc := 0x400004#64
    }
    let ms0 : MtState := {
      shared := { mem := icacheTestMem, icache := dirtyJitIcache }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    ∃ ms1 ms2 ms3 ms4 ms5,
      MtStepU Program.pureMem ms0 ms1 ∧ ms1.shared.icache 0x10000#64 = .dcCleaned ∧
      MtStepU Program.pureMem ms1 ms2 ∧ ms2.shared.icache 0x10000#64 = .dsbAfterDc ∧
      MtStepU Program.pureMem ms2 ms3 ∧ ms3.shared.icache 0x10000#64 = .icInvalidated ∧
      MtStepU Program.pureMem ms3 ms4 ∧ ms4.shared.icache 0x10000#64 = .dsbAfterIc ∧
      MtStepU Program.pureMem ms4 ms5 ∧ ms5.shared.icache 0x10000#64 = .synced := by
  dsimp only
  let ts0 : ThreadState := {
    regs := RegFile.empty.write 10#5 0x10000#64
    pc := 0x400004#64
  }
  let ms0 : MtState := {
    shared := { mem := icacheTestMem, icache := dirtyJitIcache }
    threads := fun t => if t == mainTid then some ts0 else none
  }
  let ms1 := execThreadPure ms0 mainTid ts0 (.dcCvau .x10)
  let ts1 := (ms1.threads mainTid).getD {}
  let ms2 := execThreadPure ms1 mainTid ts1 (.barrier 0xb#4 4#3)
  let ts2 := (ms2.threads mainTid).getD {}
  let ms3 := execThreadPure ms2 mainTid ts2 (.icIvau .x10)
  let ts3 := (ms3.threads mainTid).getD {}
  let ms4 := execThreadPure ms3 mainTid ts3 (.barrier 0xb#4 4#3)
  let ts4 := (ms4.threads mainTid).getD {}
  let ms5 := execThreadPure ms4 mainTid ts4 (.barrier 0xf#4 6#3)
  refine ⟨ms1, ms2, ms3, ms4, ms5, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · exact ⟨mainTid, MtStep.exec rfl rfl rfl rfl (by decide) (by decide) rfl⟩
  · exact ⟨mainTid, MtStep.exec (by decide) rfl (by decide) rfl (by decide) (by decide)
      (by have h : (ms1.toThreadSingle ts1).sve.pendingMovprfx = none := by decide
          unfold execInst; rw [h]; rfl)⟩
  · exact ⟨mainTid, MtStep.exec (by decide) rfl (by decide) rfl (by decide) (by decide)
      (by have h : (ms2.toThreadSingle ts2).sve.pendingMovprfx = none := by decide
          unfold execInst; rw [h]; rfl)⟩
  · exact ⟨mainTid, MtStep.exec (by decide) rfl (by decide) rfl (by decide) (by decide)
      (by have h : (ms3.toThreadSingle ts3).sve.pendingMovprfx = none := by decide
          unfold execInst; rw [h]; rfl)⟩
  · exact ⟨mainTid, MtStep.exec (by decide) rfl (by decide) rfl (by decide) (by decide)
      (by have h : (ms4.toThreadSingle ts4).sve.pendingMovprfx = none := by decide
          unfold execInst; rw [h]; rfl)⟩

/-- `SVC #0`, `STXR W0, W2, [X1]`, and `STXP W0, W2, W3, [X1]` encodings for `mtStepEffects` tests. -/
@[expose] public def svc0Word : BitVec 32 := 0xd4000001#32
@[expose] public def stxrW0W2X1Word : BitVec 32 := 0x88007c22#32
@[expose] public def stxpW0W2W3X1Word : BitVec 32 := 0x88200c22#32

@[expose] public def mtEffectsTestMem : Memory :=
  let m0 := Mem.mapZero Mem.empty 0x10000#64 0x1000
  let m1 := m0.writeBytes 0x10000#64 (leBytes32 0xdeadbeef#32 ++ leBytes32 0xcafebabe#32)
  mapRxBytes m1 0x400000#64
    (leBytes32 svc0Word ++ leBytes32 stxrW0W2X1Word ++ leBytes32 stxpW0W2W3X1Word)

/-- 7a. Non-last `SYS_exit` (`MtExitThreadStep` with `!isLast`) suppresses whole-process
    `.syscall (.exit code)` (leaving `syscallTrace = []`) and records `.memWrite ctid 4` for the
    `clearChildTid` write, whereas last-thread `SYS_exit` emits `.syscall (.exit code)`. -/
public theorem mtStepEffects_nonlast_exit_suppresses_process_exit_and_records_clearChildTid :
    let ctid : BitVec 64 := 0x10000#64
    let ts1 : ThreadState := {
      regs := (RegFile.empty.write 8#5 SYS_EXIT).write 0#5 7#64
      pc := 0x400000#64
      clearChildTid := some ctid
    }
    let ts2 : ThreadState := { pc := 0x400000#64 }
    let msMulti : MtState := {
      shared := { mem := mtEffectsTestMem }
      threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
    }
    let msSingle : MtState := {
      shared := { mem := mtEffectsTestMem }
      threads := fun t => if t == 1 then some ts1 else none
    }
    let ts1Exited : ThreadState := { ts1 with status := .Exited 7#64, exclMon := none, futexWait := none }
    let msMulti' : MtState := {
      msMulti with
      shared := { msMulti.shared with mem := mtEffectsTestMem.writeBytes ctid (leBytes32 0#32) }
      threads := fun t => if t == 1 then some ts1Exited else msMulti.threads t
    }
    let msSingle' : MtState := {
      msSingle with
      shared := { msSingle.shared with groupExit := some (.Exited 7#64) }
      threads := fun t => if t == 1 then some ts1Exited else msSingle.threads t
    }
    mtStepEffects Program.pureMem msMulti 1 msMulti' =
      [.pc 0x400000#64, .svcObs SYS_EXIT [7#64], .memWrite ctid 4, .varTime] ∧
    AsmCore.syscallTrace (mtStepEffects Program.pureMem msMulti 1 msMulti') = [] ∧
    AsmCore.memAccessBytes (mtStepEffects Program.pureMem msMulti 1 msMulti') = 4 ∧
    mtStepEffects Program.pureMem msSingle 1 msSingle' =
      [.pc 0x400000#64, .svcObs SYS_EXIT [7#64], .syscall (.exit 7#64)] := by
  decide

/-- 7b. `STXR` and `STXP` with `ts.exclMon = none` and `exclFails = [false]` force failure in
    `execThreadPure`, so `mtStepEffects` emits width-0 `.memWrite` events (`memAccessBytes = 0`)
    and does not leak unwritten target memory into `.nonDit` when `dit = false`. -/
public theorem mtStepEffects_stxr_and_stxp_no_monitor_force_zero_write_width :
    let ea : BitVec 64 := 0x10000#64
    let tsStxr : ThreadState := {
      regs := ((RegFile.empty.write 1#5 ea).write 2#5 0x42#64).write 3#5 0x55#64
      pc := 0x400004#64
      dit := false
      exclFails := [false]
      exclMon := none
    }
    let tsStxp : ThreadState := { tsStxr with pc := 0x400008#64 }
    let msStxr : MtState := {
      shared := { mem := mtEffectsTestMem }
      threads := fun t => if t == 1 then some tsStxr else none
    }
    let msStxp : MtState := {
      shared := { mem := mtEffectsTestMem }
      threads := fun t => if t == 1 then some tsStxp else none
    }
    let stxrInst : Instr := .stxr .W32 false (.gpr 0#5) (.gpr 1#5) (.gpr 2#5)
    let stxpInst : Instr := .stxp .W32 false (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) (.gpr 3#5)
    let effStxr := mtStepEffects Program.pureMem msStxr 1 (execThreadPure msStxr 1 tsStxr stxrInst)
    let effStxp := mtStepEffects Program.pureMem msStxp 1 (execThreadPure msStxp 1 tsStxp stxpInst)
    effStxr = [.pc 0x400004#64, .memWrite ea 0, .nonDit [0x42#64]] ∧
    AsmCore.memAccessBytes effStxr = 0 ∧
    effStxp = [.pc 0x400008#64, .memWrite ea 0, .memWrite (ea + 4#64) 0, .nonDit [0x42#64, 0x55#64]] ∧
    AsmCore.memAccessBytes effStxp = 0 := by
  decide

/-- 8. Under `tbi0 = true`, `LDXR` and `LDXP` record the untagged effective address in
    `ThreadState.exclMon`, so a sibling thread's modifying store to the untagged alias
    invalidates the reservation. -/
public theorem execThreadPure_ldxr_ldxp_untags_exclMon_under_tbi0 :
    let untagged : BitVec 64 := 0x10000#64
    let tagged : BitVec 64 := 0xab00000000010000#64
    let ts1 : ThreadState := {
      regs := RegFile.empty.write 1#5 tagged
      pc := 0x400000#64
      tbi0 := true
    }
    let ts2 : ThreadState := {
      regs := (RegFile.empty.write 1#5 untagged).write 2#5 0x12345678#64
      pc := 0x400004#64
      tbi0 := true
    }
    let ms0 : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
    }
    let msAfterLdxr := execThreadPure ms0 1 ts1 (.ldxr .W32 false (.gpr 1#5) (.gpr 0#5))
    let msAfterLdxp := execThreadPure ms0 1 ts1 (.ldxp .W32 false (.gpr 1#5) (.gpr 0#5) (.gpr 2#5))
    let msAfterStore := execThreadPure msAfterLdxr 2 ts2
      (.str .W32 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64))
    (msAfterLdxr.threads 1).bind (·.exclMon) = some ⟨untagged, 4⟩ ∧
    (msAfterLdxp.threads 1).bind (·.exclMon) = some ⟨untagged, 8⟩ ∧
    (msAfterStore.threads 1).bind (·.exclMon) = none := by
  decide

private theorem futexKeyCheck_priv_ok {vaLim : Nat} {mem : Memory} {uaddr : BitVec 64} {isPriv rw_ : Bool}
    (hp : isPriv = true) (h1 : (uaddr.toNat % 4 != 0) = false)
    (h2 : (!decide (uaddr.toNat + 4 ≤ vaLim)) = false) :
    futexKeyCheck vaLim mem uaddr isPriv rw_ = .ok () := by
  subst hp; unfold futexKeyCheck; simp [h1, h2]

/-- 9a. `MtFutexStep` `FUTEX_WAIT_BITSET_PRIVATE` (and `| FUTEX_CLOCK_REALTIME`) with `timeout = 0`
    and `val3 = FUTEX_BITSET_MATCH_ANY` matches Linux `7.3` `kernel/futex/{syscalls,waitwake}.c`:
    mismatch returns `-EAGAIN`, match parks on `uaddr`, and `FUTEX_WAKE_PRIVATE` wakes it with
    `X0 = 0` at `pc + 4`. -/
public theorem mtFutexStep_wait_bitset_mismatch_park_wake :
    let uaddr := 0x10000#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr (leBytes32 5#32)
    let mkWaitTs (op : BitVec 32) (val : BitVec 64) : ThreadState :=
      { regs := (((((RegFile.empty.write 0#5 uaddr).write 1#5 (op.zeroExtend 64)).write
          2#5 val).write 3#5 0#64).write 5#5 (FUTEX_BITSET_MATCH_ANY.zeroExtend 64)).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let tsMismatch := mkWaitTs FUTEX_WAIT_BITSET_PRIVATE 9#64
    let tsMatch := mkWaitTs FUTEX_WAIT_BITSET_PRIVATE 5#64
    let tsClockRt := mkWaitTs (FUTEX_WAIT_BITSET_PRIVATE ||| FUTEX_CLOCK_REALTIME) 9#64
    let tsWake : ThreadState :=
      { regs := (((RegFile.empty.write 0#5 uaddr).write
          1#5 (FUTEX_WAKE_PRIVATE.zeroExtend 64)).write 2#5 1#64).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let mkMs1 (ts : ThreadState) : MtState :=
      { shared := { mem := mem }, threads := fun t => if t == 1 then some ts else none }
    let ms2 : MtState :=
      { shared := { mem := mem }
        threads := fun t => if t == 1 then some tsMatch else if t == 2 then some tsWake else none }
    (∀ ms', MtFutexStep (mkMs1 tsMismatch) 1 tsMismatch ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) =
        some (-EAGAIN, 0x400004#64, none)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsClockRt) 1 tsClockRt ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) =
        some (-EAGAIN, 0x400004#64, none)) ∧
    (∃ msParked msWoken,
      MtFutexStep ms2 1 tsMatch msParked ∧
      (msParked.threads 1).map (fun t => (t.pc, t.futexWait)) = some (0x400000#64, some uaddr) ∧
      MtFutexStep msParked 2 tsWake msWoken ∧
      (msWoken.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) =
        some (0#64, 0x400004#64, none) ∧
      (msWoken.threads 2).map (fun t => (t.regs.read 0#5, t.pc)) =
        some (1#64, 0x400004#64)) := by
  intro uaddr mem mkWaitTs tsMismatch tsMatch tsClockRt tsWake mkMs1 ms2
  refine ⟨?_, ?_, ?_⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · let ts1Parked : ThreadState :=
      { tsMatch with futexWait := some uaddr, futexBitset := FUTEX_BITSET_MATCH_ANY, exclMon := none }
    let msParked : MtState := ms2.setThread 1 ts1Parked
    let ts2Ret : ThreadState :=
      { tsWake with regs := tsWake.regs.write 0#5 1#64, pc := 0x400004#64, exclMon := none }
    let msWoken : MtState := {
      msParked with
      threads := fun t =>
        if t == 2 then some ts2Ret
        else if t ∈ ([1] : List Tid) then
          (msParked.threads t).map fun wts =>
            { wts with
              regs := wts.regs.write 0#5 0#64
              pc := wts.pc + 4#64
              sve := ts1Parked.sve
              futexWait := none
              exclMon := none }
        else msParked.threads t }
    refine ⟨msParked, msWoken, ?_, rfl, ?_, rfl, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_left (by decide), ite_eq_right (by decide)]
      refine ⟨tsMatch.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only []
      rw [ite_eq_left (by decide)]
      have hpriv : (BitVec.truncate 32 (CpuState.readReg64 (ms2.toThreadSingle tsMatch) Reg.x1) &&&
          FUTEX_PRIVATE_FLAG != 0#32) = true := by decide
      rw [hpriv]; rfl
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨tsWake.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide)]
      dsimp only [futexKeyCheck]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨[1], fun _ => ts1Parked.sve, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt; exact ⟨ts1Parked, rfl, rfl, rfl, by decide, by decide, rfl, rfl⟩

/-- 9b. `MtFutexStep` `FUTEX_WAIT_BITSET` boundary & fail-closed checks:
    - `val3 = 0` returns `-EINVAL` even on unmapped `uaddr = 0` (`waitwake.c:707` before `get_futex_key`).
    - partial non-zero `val3 = 1` parks on `uaddr` recording `futexBitset = 1#32`.
    - non-null `timeout = 1` fails closed (`"unmodeled futex wait timeout"`).
    - `FUTEX_WAIT | FUTEX_CLOCK_REALTIME` fails closed (`"unmodeled futex op"`). -/
public theorem mtFutexStep_wait_bitset_errors_and_fail_closed :
    let uaddr := 0x10000#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr (leBytes32 5#32)
    let mkTs (addr : BitVec 64) (op : BitVec 32) (timeout : BitVec 64) (val3 : BitVec 32) : ThreadState :=
      { regs := (((((RegFile.empty.write 0#5 addr).write 1#5 (op.zeroExtend 64)).write
          2#5 5#64).write 3#5 timeout).write 5#5 (val3.zeroExtend 64)).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let tsZeroBitset := mkTs 0#64 FUTEX_WAIT_BITSET_PRIVATE 0#64 0#32
    let tsPartialBitset := mkTs uaddr FUTEX_WAIT_BITSET_PRIVATE 0#64 1#32
    let tsTimeout := mkTs uaddr FUTEX_WAIT_BITSET_PRIVATE 1#64 FUTEX_BITSET_MATCH_ANY
    let tsWaitClockRt := mkTs uaddr (FUTEX_WAIT ||| FUTEX_CLOCK_REALTIME) 0#64 0#32
    let mkMs1 (ts : ThreadState) : MtState :=
      { shared := { mem := mem }, threads := fun t => if t == 1 then some ts else none }
    (∀ ms', MtFutexStep (mkMs1 tsZeroBitset) 1 tsZeroBitset ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) =
        some (-EINVAL, 0x400004#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsPartialBitset) 1 tsPartialBitset ms' →
      (ms'.threads 1).map (fun t => (t.pc, t.futexWait, t.futexBitset, t.status)) =
        some (0x400000#64, some uaddr, 1#32, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsTimeout) 1 tsTimeout ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled futex wait timeout")) ∧
    (∀ ms', MtFutexStep (mkMs1 tsWaitClockRt) 1 tsWaitClockRt ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled futex op")) := by
  intro uaddr mem mkTs tsZeroBitset tsPartialBitset tsTimeout tsWaitClockRt mkMs1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at hms'
    dsimp only [] at hms'
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_left (by decide)] at h
    rw [h]; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    rw [h]; rfl

private theorem mtState_shared_mk (sh : SharedState) (th : Tid → Option ThreadState) :
    ({ shared := sh, threads := th } : MtState).shared = sh := rfl

/-- 9c. `MtFutexStep` `FUTEX_WAIT_BITSET` + `FUTEX_WAKE_BITSET`:
    partial bitset `0x1#32` parks on `uaddr`, disjoint `0x2#32` wake cannot wake it (`0`),
    overlapping `0x3#32` wakes it (`1`), `val3 = 0` returns `-EINVAL` even on `uaddr = 0`,
    and `FUTEX_WAKE_BITSET | FUTEX_CLOCK_REALTIME` fails closed (`"unmodeled futex op"`). -/
public theorem mtFutexStep_wake_bitset_matching_and_errors :
    let uaddr := 0x10000#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr (leBytes32 5#32)
    let mkTs (addr : BitVec 64) (op : BitVec 32) (val : BitVec 64) (val3 : BitVec 32) : ThreadState :=
      { regs := (((((RegFile.empty.write 0#5 addr).write 1#5 (op.zeroExtend 64)).write 2#5 val).write
          3#5 0#64).write 5#5 (val3.zeroExtend 64)).write 8#5 SYS_FUTEX, pc := 0x400000#64 }
    let tsWait := mkTs uaddr FUTEX_WAIT_BITSET_PRIVATE 5#64 0x1#32
    let tsWakeDisj := mkTs uaddr FUTEX_WAKE_BITSET_PRIVATE 1#64 0x2#32
    let tsWakeOver := mkTs uaddr FUTEX_WAKE_BITSET_PRIVATE 1#64 0x3#32
    let tsWakeZero := mkTs 0#64 FUTEX_WAKE_BITSET 1#64 0#32
    let tsWakeClockRt := mkTs uaddr (FUTEX_WAKE_BITSET ||| FUTEX_CLOCK_REALTIME) 1#64 0x1#32
    let ms0 : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some tsWait else if t == 2 then some tsWakeDisj else none⟩
    let mkMs1 (ts : ThreadState) : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some ts else none⟩
    (∃ msParked msDisj msWoken,
      MtFutexStep ms0 1 tsWait msParked ∧
      (msParked.threads 1).map (fun t => (t.futexWait, t.futexBitset)) = some (some uaddr, 0x1#32) ∧
      MtFutexStep msParked 2 tsWakeDisj msDisj ∧
      (∀ ms', MtFutexStep msParked 2 tsWakeDisj ms' →
        (ms'.threads 1).map (fun t => (t.futexWait, t.futexBitset)) = some (some uaddr, 0x1#32) ∧
        (ms'.threads 2).map (fun t => (t.regs.read 0#5, t.pc)) = some (0#64, 0x400004#64)) ∧
      MtFutexStep (msParked.setThread 2 tsWakeOver) 2 tsWakeOver msWoken ∧
      (msWoken.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (0#64, 0x400004#64, none) ∧
      (msWoken.threads 2).map (fun t => (t.regs.read 0#5, t.pc)) = some (1#64, 0x400004#64)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsWakeZero) 1 tsWakeZero ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-EINVAL, 0x400004#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsWakeClockRt) 1 tsWakeClockRt ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled futex op")) := by
  intro uaddr mem mkTs tsWait tsWakeDisj tsWakeOver tsWakeZero tsWakeClockRt ms0 mkMs1
  refine ⟨?_, ?_, ?_⟩
  · let ts1Parked : ThreadState := { tsWait with futexWait := some uaddr, futexBitset := 0x1#32, exclMon := none }
    let msParked : MtState := ms0.setThread 1 ts1Parked
    let mkWakeMs (m : MtState) (ts2 : ThreadState) (ret : BitVec 64) (ws : List Tid) : MtState :=
      { m with threads := fun t =>
          if t == 2 then some { ts2 with regs := ts2.regs.write 0#5 ret, pc := 0x400004#64, exclMon := none }
          else if t ∈ ws then (m.threads t).map fun wts =>
            { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := ts1Parked.sve }
          else m.threads t }
    refine ⟨msParked, mkWakeMs msParked tsWakeDisj 0#64 [], mkWakeMs (msParked.setThread 2 tsWakeOver) tsWakeOver 1#64 [1],
      ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · unfold MtFutexStep; rw [ite_eq_left (by decide), ite_eq_right (by decide)]
      refine ⟨tsWait.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only []
      rw [ite_eq_left (by decide)]
      have hpriv : (BitVec.truncate 32 (CpuState.readReg64 (ms0.toThreadSingle tsWait) Reg.x1) &&&
          FUTEX_PRIVATE_FLAG != 0#32) = true := by decide
      rw [hpriv]; rfl
    · unfold MtFutexStep; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨tsWakeDisj.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)]
      refine ⟨[], fun _ => ts1Parked.sve, by decide, by decide, ?_, rfl⟩; intro _ h; cases h
    · intro ms' h
      unfold MtFutexStep at h; rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
      rcases h with ⟨_, _, _, h⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)] at h
      rcases h with ⟨woken, _, _, _, hwoken, hms'⟩
      cases woken with
      | nil => rw [hms']; exact ⟨rfl, rfl⟩
      | cons wt _ =>
        rcases hwoken wt (by simp) with ⟨wts, hth, _, hwait, _, hbit, _, _⟩
        by_cases h1 : wt = 1
        · subst h1; simp [msParked, MtState.setThread] at hth; subst hth; exact absurd hbit (by decide)
        · by_cases h2 : wt = 2
          · subst h2; simp [msParked, ms0, tsWakeDisj, mkTs, MtState.setThread] at hth; subst hth; simp at hwait
          · simp [msParked, ms0, MtState.setThread, h1, h2] at hth
    · unfold MtFutexStep; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨tsWakeOver.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)]
      refine ⟨[1], fun _ => ts1Parked.sve, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt; exact ⟨ts1Parked, rfl, rfl, rfl, by decide, by decide, rfl, rfl⟩
  · intro ms' h
    unfold MtFutexStep at h; rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩; rw [ite_eq_left (by decide)] at hms'; rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    rw [h]; rfl

/-- 9d. `MtFutexStep` `FUTEX_REQUEUE_PRIVATE` & `FUTEX_CMP_REQUEUE_PRIVATE`:
    negative `nr_wake`/`nr_requeue` returns `-EINVAL`, mismatch returns `-EAGAIN`, matching
    `CMP_REQUEUE` (`1, 1`) wakes 1 waiter and requeues the other to `uaddr2` preserving
    `futexBitset = 0x4#32` (returning `2`), and `FUTEX_WAKE_BITSET_PRIVATE` wakes it on `uaddr2`. -/
public theorem mtFutexStep_requeue_and_cmp_requeue :
    let uaddr1 := 0x10000#64
    let uaddr2 := 0x10004#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr1 (leBytes32 5#32)
    let mkReqTs (op : BitVec 32) (val val2 : BitVec 64) (val3 : BitVec 32) : ThreadState :=
      { regs := ((((((RegFile.empty.write 0#5 uaddr1).write 1#5 (op.zeroExtend 64)).write 2#5 val).write
          3#5 val2).write 4#5 uaddr2).write 5#5 (val3.zeroExtend 64)).write 8#5 SYS_FUTEX, pc := 0x400000#64 }
    let tsNegWake := mkReqTs FUTEX_REQUEUE_PRIVATE ((-1#32).zeroExtend 64) 1#64 0#32
    let tsNegRequeue := mkReqTs FUTEX_CMP_REQUEUE_PRIVATE 1#64 ((-1#32).zeroExtend 64) 5#32
    let tsMismatch := mkReqTs FUTEX_CMP_REQUEUE_PRIVATE 1#64 1#64 9#32
    let tsCmpOk := mkReqTs FUTEX_CMP_REQUEUE_PRIVATE 1#64 1#64 5#32
    let tsWait1 : ThreadState := { pc := 0x400000#64, futexWait := some uaddr1, futexBitset := 0x1#32 }
    let tsWait2 : ThreadState := { pc := 0x400000#64, futexWait := some uaddr1, futexBitset := 0x4#32 }
    let tsWake2 : ThreadState :=
      { regs := (((((RegFile.empty.write 0#5 uaddr2).write 1#5 (FUTEX_WAKE_BITSET_PRIVATE.zeroExtend 64)).write
          2#5 1#64).write 3#5 0#64).write 5#5 ((0x4#32).zeroExtend 64)).write 8#5 SYS_FUTEX, pc := 0x400000#64 }
    let mkMs1 (ts : ThreadState) : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some ts else none⟩
    let ms0 : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some tsWait1 else if t == 2 then some tsWait2
        else if t == 3 then some tsCmpOk else if t == 4 then some tsWake2 else none⟩
    (∀ ms', MtFutexStep (mkMs1 tsNegWake) 1 tsNegWake ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-EINVAL, 0x400004#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsNegRequeue) 1 tsNegRequeue ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-EINVAL, 0x400004#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsMismatch) 1 tsMismatch ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-EAGAIN, 0x400004#64, .Running)) ∧
    (∃ msReq msWoken,
      MtFutexStep ms0 3 tsCmpOk msReq ∧
      (msReq.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (0#64, 0x400004#64, none) ∧
      (msReq.threads 2).map (fun t => (t.pc, t.futexWait, t.futexBitset)) = some (0x400000#64, some uaddr2, 0x4#32) ∧
      (msReq.threads 3).map (fun t => (t.regs.read 0#5, t.pc)) = some (2#64, 0x400004#64) ∧
      MtFutexStep msReq 4 tsWake2 msWoken ∧
      (msWoken.threads 2).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (0#64, 0x400004#64, none) ∧
      (msWoken.threads 4).map (fun t => (t.regs.read 0#5, t.pc)) = some (1#64, 0x400004#64)) := by
  intro uaddr1 uaddr2 mem mkReqTs tsNegWake tsNegRequeue tsMismatch tsCmpOk tsWait1 tsWait2 tsWake2 mkMs1 ms0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩; rw [ite_eq_left (by decide)] at hms'; rw [hms']; rfl
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩; rw [ite_eq_left (by decide)] at hms'; rw [hms']; rfl
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · let msReq : MtState := { ms0 with
      threads := fun t =>
        if t == 3 then some { tsCmpOk with regs := tsCmpOk.regs.write 0#5 2#64, pc := 0x400004#64, exclMon := none }
        else if t ∈ ([1] : List Tid) then (ms0.threads t).map fun wts =>
          { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsWait1.sve }
        else if t ∈ ([2] : List Tid) then (ms0.threads t).map fun rts => { rts with futexWait := some uaddr2 }
        else ms0.threads t }
    let msWoken : MtState := { msReq with
      threads := fun t =>
        if t == 4 then some { tsWake2 with regs := tsWake2.regs.write 0#5 1#64, pc := 0x400004#64, exclMon := none }
        else if t ∈ ([2] : List Tid) then (msReq.threads t).map fun wts =>
          { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsWait2.sve }
        else msReq.threads t }
    refine ⟨msReq, msWoken, ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
    · unfold MtFutexStep; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨tsCmpOk.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
        futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      refine ⟨[1], [2], fun _ => tsWait1.sve, by decide, by decide, by decide,
        by decide, by decide, Or.inr rfl, ?_, ?_, rfl⟩
      · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsWait1, rfl, rfl, rfl, by decide, rfl, rfl⟩
      · intro rt hrt; simp at hrt; subst hrt; exact ⟨tsWait2, rfl, rfl, rfl, by decide⟩
    · unfold MtFutexStep; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨tsWake2.sve, rfl, rfl, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)]
      refine ⟨[2], fun _ => tsWait2.sve, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt
      exact ⟨{ tsWait2 with futexWait := some uaddr2 }, rfl, rfl, rfl, by decide, by decide, rfl, rfl⟩

/-- 9e. `MtFutexStep` `FUTEX_WAKE_OP_PRIVATE` atomic update, conditional wake, and `ExclMonitor`
    invalidation:
    - `FUTEX_OP_ADD` + `FUTEX_OP_CMP_EQ` (true): updates `*uaddr2` (`10 → 13`), wakes waiters on
      both `uaddr1` and `uaddr2`, returns `2`, clears a sibling's overlapping `ExclMonitor` on
      `uaddr2`, and preserves a sibling's disjoint `ExclMonitor` on `uaddr1`.
    - `FUTEX_OP_OR | FUTEX_OP_OPARG_SHIFT` + `FUTEX_OP_CMP_LT` (false, with negative 12-bit
      `cmparg = -1`): updates `*uaddr2` (`10 → 14`), wakes `uaddr1` only (returning `1`), and
      cannot wake the waiter on `uaddr2`. -/
public theorem mtFutexStep_wake_op_add_eq_and_or_shift_lt :
    let uaddr1 := 0x10000#64
    let uaddr2 := 0x10004#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr2 (leBytes32 10#32)
    let mkWakeOpTs (val3 : BitVec 32) : ThreadState :=
      { regs := ((((((RegFile.empty.write 0#5 uaddr1).write 1#5 (FUTEX_WAKE_OP_PRIVATE.zeroExtend 64)).write
          2#5 1#64).write 3#5 1#64).write 4#5 uaddr2).write 5#5 (val3.zeroExtend 64)).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let val3AddEq : BitVec 32 := (FUTEX_OP_ADD <<< 28) ||| (FUTEX_OP_CMP_EQ <<< 24) ||| (3#32 <<< 12) ||| 10#32
    let val3OrLt : BitVec 32 := ((FUTEX_OP_OR ||| FUTEX_OP_OPARG_SHIFT) <<< 28) ||| (FUTEX_OP_CMP_LT <<< 24) ||| (2#32 <<< 12) ||| 0xfff#32
    let tsWait1 : ThreadState := { pc := 0x400000#64, futexWait := some uaddr1 }
    let tsWait2 : ThreadState := { pc := 0x400000#64, futexWait := some uaddr2 }
    let tsAdd := mkWakeOpTs val3AddEq
    let tsOr := mkWakeOpTs val3OrLt
    let tsMonOverlap : ThreadState := { pc := 0x400000#64, exclMon := some ⟨uaddr2, 4⟩ }
    let tsMonDisjoint : ThreadState := { pc := 0x400000#64, exclMon := some ⟨uaddr1, 4⟩ }
    let msAdd : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some tsWait1 else if t == 2 then some tsWait2
        else if t == 3 then some tsAdd else if t == 4 then some tsMonOverlap
        else if t == 5 then some tsMonDisjoint else none⟩
    let msOr : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some tsWait1 else if t == 2 then some tsWait2
        else if t == 3 then some tsOr else none⟩
    (∃ msAdd',
      MtFutexStep msAdd 3 tsAdd msAdd' ∧ msAdd'.shared.mem.read32 uaddr2 = 13#32 ∧
      (msAdd'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (0#64, 0x400004#64, none) ∧
      (msAdd'.threads 2).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (0#64, 0x400004#64, none) ∧
      (msAdd'.threads 3).map (fun t => (t.regs.read 0#5, t.pc)) = some (2#64, 0x400004#64) ∧
      (msAdd'.threads 4).bind (·.exclMon) = none ∧
      (msAdd'.threads 5).bind (·.exclMon) = some ⟨uaddr1, 4⟩) ∧
    (∃ msOr',
      MtFutexStep msOr 3 tsOr msOr' ∧ msOr'.shared.mem.read32 uaddr2 = 14#32 ∧
      (msOr'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (0#64, 0x400004#64, none) ∧
      (msOr'.threads 2).map (·.futexWait) = some (some uaddr2) ∧
      (msOr'.threads 3).map (fun t => (t.regs.read 0#5, t.pc)) = some (1#64, 0x400004#64)) ∧
    (∀ ms', MtFutexStep msOr 3 tsOr ms' →
      ms'.shared.mem.read32 uaddr2 = 14#32 ∧ (ms'.threads 2).map (·.futexWait) = some (some uaddr2)) := by
  intro uaddr1 uaddr2 mem mkWakeOpTs val3AddEq val3OrLt tsWait1 tsWait2 tsAdd tsOr tsMonOverlap tsMonDisjoint msAdd msOr
  have hdecOr : futexWakeOpDecode ((CpuState.readReg64 (msOr.toThreadSingle tsOr) Reg.x5).truncate 32) =
      (2#32, 2#32, 4#32, 0xffffffff#32) := by decide
  have hcompOr0 : futexWakeOpCompute 2#32 0#32 4#32 = some 4#32 := by decide
  have holdOr : msOr.shared.mem.read32 (CpuState.readReg64 (msOr.toThreadSingle tsOr) Reg.x4) = 10#32 := by decide
  have hcompOr1 : futexWakeOpCompute 2#32 10#32 4#32 = some 14#32 := by decide
  have hcmpOr : futexWakeOpCmp 2#32 10#32 0xffffffff#32 = some false := by decide
  refine ⟨?_, ?_, ?_⟩
  · let mem1 := mem.writeBytes uaddr2 (leBytes32 13#32)
    let threadsBase := MtState.invalidateOtherMonitors msAdd.threads 3 mem mem1
    let msAdd' : MtState := ⟨{ msAdd.shared with mem := mem1 }, fun t =>
      if t == 3 then some { tsAdd with regs := tsAdd.regs.write 0#5 2#64, pc := 0x400004#64, exclMon := none }
      else if t ∈ ([1] : List Tid) ∨ t ∈ ([2] : List Tid) then (msAdd.threads t).map fun wts =>
        { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsWait1.sve }
      else threadsBase t⟩
    refine ⟨msAdd', ?_, by decide, rfl, rfl, rfl, by decide, by decide⟩
    unfold MtFutexStep; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨tsAdd.sve, rfl, rfl, ?_⟩
    have hdec : futexWakeOpDecode ((CpuState.readReg64 (msAdd.toThreadSingle tsAdd) Reg.x5).truncate 32) = (1#32, 0#32, 3#32, 10#32) := by decide
    have hold : msAdd.shared.mem.read32 (CpuState.readReg64 (msAdd.toThreadSingle tsAdd) Reg.x4) = 10#32 := by decide
    rw [futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide), hdec]
    dsimp only [futexWakeOpCompute]
    rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      hold, ite_eq_right (by decide), ite_eq_left (by decide)]
    dsimp only [futexWakeOpCmp]; rw [ite_eq_left (by decide)]
    refine ⟨[1], [2], fun _ => tsWait1.sve, by decide, by decide, by decide, by decide, by decide, ?_, ?_, rfl⟩
    · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsWait1, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsWait2, rfl, rfl, rfl, by decide, rfl, rfl⟩
  · let mem1 := mem.writeBytes uaddr2 (leBytes32 14#32)
    let threadsBase := MtState.invalidateOtherMonitors msOr.threads 3 mem mem1
    let msOr' : MtState := ⟨{ msOr.shared with mem := mem1 }, fun t =>
      if t == 3 then some { tsOr with regs := tsOr.regs.write 0#5 1#64, pc := 0x400004#64, exclMon := none }
      else if t ∈ ([1] : List Tid) ∨ t ∈ ([] : List Tid) then (msOr.threads t).map fun wts =>
        { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsWait1.sve }
      else threadsBase t⟩
    refine ⟨msOr', ?_, by decide, rfl, rfl, rfl⟩
    unfold MtFutexStep; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨tsOr.sve, rfl, rfl, ?_⟩
    rw [futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide), hdecOr]
    dsimp only []; rw [hcompOr0, ite_eq_right (by decide), ite_eq_right (by decide), holdOr, hcompOr1, hcmpOr]
    refine ⟨[1], [], fun _ => tsWait1.sve, by decide, by decide, ?_, by decide, by decide, ?_, ?_, rfl⟩
    · intro _ h; cases h
    · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsWait1, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · intro _ h; cases h
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, h⟩
    rw [futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide), hdecOr] at h
    dsimp only [] at h; rw [hcompOr0, ite_eq_right (by decide), ite_eq_right (by decide), holdOr, hcompOr1, hcmpOr] at h
    rcases h with ⟨woken1, woken2, _, _, _, _, _, hw2len, hw1, _, hms'⟩
    have hw2 : woken2 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw2len)
    have h2not1 : (2 : Tid) ∉ woken1 := by
      intro hmem; rcases hw1 2 hmem with ⟨wts, hth, _, hwait, _, _, _⟩
      simp [msOr] at hth; subst hth; exact absurd hwait (by decide)
    rw [hms']
    refine ⟨by rw [mtState_shared_mk]; decide, ?_⟩
    have hnot : ¬ ((2 : Tid) ∈ woken1 ∨ (2 : Tid) ∈ woken2) := by simp [h2not1, hw2]
    simp only [show ((2 : Tid) == 3) = false by decide, ite_false, hnot]; rfl

/-- 9f. `MtFutexStep` `FUTEX_WAKE_OP_PRIVATE` error paths: invalid `opCode = 5` returns `-ENOSYS`
    before touching `*uaddr2`, invalid `cmpCode = 6` returns `-ENOSYS` after updating `*uaddr2`,
    and unmapped `uaddr2` returns `-EFAULT` leaving mapped memory unchanged. -/
public theorem mtFutexStep_wake_op_errors :
    let uaddr1 := 0x10000#64
    let uaddr2 := 0x10004#64
    let unmapped := 0x20000#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr2 (leBytes32 10#32)
    let mkTs (addr2 : BitVec 64) (val3 : BitVec 32) : ThreadState :=
      { regs := ((((((RegFile.empty.write 0#5 uaddr1).write 1#5 (FUTEX_WAKE_OP_PRIVATE.zeroExtend 64)).write
          2#5 1#64).write 3#5 1#64).write 4#5 addr2).write 5#5 (val3.zeroExtend 64)).write 8#5 SYS_FUTEX, pc := 0x400000#64 }
    let tsBadOp := mkTs uaddr2 ((5#32 <<< 28) ||| (FUTEX_OP_CMP_EQ <<< 24))
    let tsBadCmp := mkTs uaddr2 ((FUTEX_OP_ADD <<< 28) ||| (6#32 <<< 24) ||| (7#32 <<< 12))
    let tsUnmapped := mkTs unmapped ((FUTEX_OP_ADD <<< 28) ||| (FUTEX_OP_CMP_EQ <<< 24) ||| (1#32 <<< 12))
    let mkMs1 (ts : ThreadState) : MtState := ⟨{ mem := mem }, fun t => if t == 1 then some ts else none⟩
    (∀ ms', MtFutexStep (mkMs1 tsBadOp) 1 tsBadOp ms' →
      ms'.shared.mem.read32 uaddr2 = 10#32 ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-ENOSYS, 0x400004#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsBadCmp) 1 tsBadCmp ms' →
      ms'.shared.mem.read32 uaddr2 = 17#32 ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-ENOSYS, 0x400004#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 tsUnmapped) 1 tsUnmapped ms' →
      ms'.shared.mem.read32 uaddr2 = 10#32 ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.status)) = some (-EFAULT, 0x400004#64, .Running)) := by
  intro uaddr1 uaddr2 unmapped mem mkTs tsBadOp tsBadCmp tsUnmapped mkMs1
  refine ⟨?_, ?_, ?_⟩
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    have hdec : futexWakeOpDecode ((CpuState.readReg64 ((mkMs1 tsBadOp).toThreadSingle tsBadOp) Reg.x5).truncate 32) = (5#32, 0#32, 0#32, 0#32) := by decide
    have hcomp : futexWakeOpCompute 5#32 0#32 0#32 = none := by decide
    rw [futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide), hdec] at hms'
    dsimp only [] at hms'; rw [hcomp] at hms'
    rw [hms']; exact ⟨by exact (by decide : mem.read32 uaddr2 = 10#32), rfl⟩
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    have hdec : futexWakeOpDecode ((CpuState.readReg64 ((mkMs1 tsBadCmp).toThreadSingle tsBadCmp) Reg.x5).truncate 32) = (1#32, 6#32, 7#32, 0#32) := by decide
    have hcomp0 : futexWakeOpCompute 1#32 0#32 7#32 = some 7#32 := by decide
    have hold : (mkMs1 tsBadCmp).shared.mem.read32 (CpuState.readReg64 ((mkMs1 tsBadCmp).toThreadSingle tsBadCmp) Reg.x4) = 10#32 := by decide
    have hcomp1 : futexWakeOpCompute 1#32 10#32 7#32 = some 17#32 := by decide
    have hcmp : futexWakeOpCmp 6#32 10#32 0#32 = none := by decide
    rw [futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide), hdec] at hms'
    dsimp only [] at hms'
    rw [hcomp0, ite_eq_right (by decide), ite_eq_right (by decide), hold, hcomp1, hcmp] at hms'
    rw [hms']; exact ⟨by rw [mtState_shared_mk]; decide, rfl⟩
  · intro ms' h; unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, hms'⟩
    have hdec : futexWakeOpDecode ((CpuState.readReg64 ((mkMs1 tsUnmapped).toThreadSingle tsUnmapped) Reg.x5).truncate 32) = (1#32, 0#32, 1#32, 0#32) := by decide
    have hcomp0 : futexWakeOpCompute 1#32 0#32 1#32 = some 1#32 := by decide
    rw [futexKeyCheck_priv_ok (by decide) (by decide) (by decide),
      futexKeyCheck_priv_ok (by decide) (by decide) (by decide), hdec] at hms'
    dsimp only [] at hms'; rw [hcomp0, ite_eq_left (by decide)] at hms'
    rw [hms']; exact ⟨by exact (by decide : mem.read32 uaddr2 = 10#32), rfl⟩

/-- MT-F1: `FUTEX_WAKE_PRIVATE` with `val = 0` and `val = -1` each permit waking 1 waiting thread
    (matching Linux `futex_wake` without `FLAGS_STRICT`: `if (++ret >= nr_wake) break;`). -/
public theorem mtFutexStep_wake_nonpos_val_wakes_one :
    let uaddr := 0x10000#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr (leBytes32 5#32)
    let tsWait : ThreadState :=
      { regs := RegFile.empty, pc := 0x400000#64, futexWait := some uaddr,
        futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := true }
    let mkWake (val : BitVec 64) : ThreadState :=
      { regs := (((RegFile.empty.write 0#5 uaddr).write
          1#5 (FUTEX_WAKE_PRIVATE.zeroExtend 64)).write 2#5 val).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let tsWake0 := mkWake 0#64
    let tsWakeNeg := mkWake (-1#64)
    let mkMs (tw : ThreadState) : MtState :=
      { shared := { mem := mem }
        threads := fun t => if t == 1 then some tsWait else if t == 2 then some tw else none }
    (∃ ms', MtFutexStep (mkMs tsWake0) 2 tsWake0 ms' ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) =
        some (0#64, 0x400004#64, none) ∧
      (ms'.threads 2).map (fun t => (t.regs.read 0#5, t.pc)) = some (1#64, 0x400004#64)) ∧
    (∃ ms', MtFutexStep (mkMs tsWakeNeg) 2 tsWakeNeg ms' ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) =
        some (0#64, 0x400004#64, none) ∧
      (ms'.threads 2).map (fun t => (t.regs.read 0#5, t.pc)) = some (1#64, 0x400004#64)) := by
  intro uaddr mem tsWait mkWake tsWake0 tsWakeNeg mkMs
  refine ⟨?_, ?_⟩
  · let ms' : MtState := { mkMs tsWake0 with
      threads := fun t =>
        if t == 2 then some { tsWake0 with regs := tsWake0.regs.write 0#5 1#64, pc := 0x400004#64, exclMon := none }
        else if t ∈ ([1] : List Tid) then ((mkMs tsWake0).threads t).map fun wts =>
          { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsWait.sve }
        else (mkMs tsWake0).threads t }
    refine ⟨ms', ?_, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨tsWake0.sve, rfl, rfl, ?_⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)]
    refine ⟨[1], fun _ => tsWait.sve, by decide, by decide, ?_, rfl⟩
    intro wt hwt; simp at hwt; subst hwt; exact ⟨tsWait, rfl, rfl, rfl, by decide, by decide, rfl, rfl⟩
  · let ms' : MtState := { mkMs tsWakeNeg with
      threads := fun t =>
        if t == 2 then some { tsWakeNeg with regs := tsWakeNeg.regs.write 0#5 1#64, pc := 0x400004#64, exclMon := none }
        else if t ∈ ([1] : List Tid) then ((mkMs tsWakeNeg).threads t).map fun wts =>
          { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsWait.sve }
        else (mkMs tsWakeNeg).threads t }
    refine ⟨ms', ?_, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨tsWakeNeg.sve, rfl, rfl, ?_⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)]
    refine ⟨[1], fun _ => tsWait.sve, by decide, by decide, ?_, rfl⟩
    intro wt hwt; simp at hwt; subst hwt; exact ⟨tsWait, rfl, rfl, rfl, by decide, by decide, rfl, rfl⟩

private theorem futexKeyCheck_shared_ok {vaLim : Nat} {mem : Memory} {uaddr : BitVec 64} {isPriv rw_ : Bool}
    (hp : isPriv = false) (h1 : (uaddr.toNat % 4 != 0) = false)
    (h2 : (!decide (uaddr.toNat + 4 ≤ vaLim)) = false)
    (hw : mem.canWrite uaddr 4 = true) :
    futexKeyCheck vaLim mem uaddr isPriv rw_ = .ok () := by
  subst hp; unfold futexKeyCheck; simp [h1, h2, hw]

private theorem futexKeyCheck_shared_ro_trap {vaLim : Nat} {mem : Memory} {uaddr : BitVec 64} {isPriv rw_ : Bool}
    (hp : isPriv = false) (hrw : rw_ = false) (h1 : (uaddr.toNat % 4 != 0) = false)
    (h2 : (!decide (uaddr.toNat + 4 ≤ vaLim)) = false)
    (hnw : mem.canWrite uaddr 4 = false) (hr : mem.allPerm (·.r) uaddr 4 = true) :
    futexKeyCheck vaLim mem uaddr isPriv rw_ = .trap "unmodeled shared futex on non-writable memory" := by
  subst hp; subst hrw; unfold futexKeyCheck; simp [h1, h2, hnw, hr]

/-- MT-F2: `MtExitThreadStep` on a thread with `clearChildTid = some ctid` clears `*ctid := 0` and
    wakes a parent thread parked in shared `FUTEX_WAIT` (`futexPrivate = false`) on `ctid`. -/
public theorem mtExitThreadStep_clearChildTid_wakes_shared_waiter :
    let ctid := 0x10000#64
    let mem : Memory := oneRwPageMem.writeBytes ctid (leBytes32 2#32)
    let tsParent : ThreadState :=
      { regs := RegFile.empty, pc := 0x400000#64, futexWait := some ctid,
        futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := false }
    let tsChild : ThreadState :=
      { regs := (RegFile.empty.write 0#5 0#64).write 8#5 SYS_EXIT, pc := 0x400010#64,
        clearChildTid := some ctid }
    let ms0 : MtState :=
      { shared := { mem := mem }
        threads := fun t => if t == 1 then some tsParent else if t == 2 then some tsChild else none }
    ∃ ms', MtExitThreadStep ms0 2 tsChild ms' ∧
      ms'.shared.mem.read32 ctid = 0#32 ∧
      (ms'.threads 2).map (·.status) = some (.Exited 0#64) ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) =
        some (0#64, 0x400004#64, none) := by
  intro ctid mem tsParent tsChild ms0
  let mem' := mem.writeBytes ctid (leBytes32 0#32)
  let tsChild' : ThreadState :=
    { tsChild with status := .Exited 0#64, futexWait := none, exclMon := none }
  let threadsBase := MtState.invalidateOtherMonitors ms0.threads 2 mem mem'
  let ms' : MtState := {
    ms0 with
    shared := { ms0.shared with mem := mem' }
    threads := fun t =>
      if t == 2 then some tsChild'
      else if t ∈ ([1] : List Tid) then (threadsBase t).map fun wts =>
        { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := tsParent.sve }
      else threadsBase t }
  refine ⟨ms', ?_, by decide +kernel, rfl, by
    simp only [ms', threadsBase, MtState.invalidateOtherMonitors, ms0, tsParent]; rfl⟩
  unfold MtExitThreadStep
  refine ⟨false, tsChild.sve, rfl, rfl, ⟨(fun h => by cases h), (fun h => ?_)⟩, ?_⟩
  · exact False.elim (h 1 tsParent (by decide) rfl rfl)
  · have hPartial : ((!false && (!validUserWrite4Addr mem ctid && partialUserWrite4Addr mem ctid))) = false := by
      decide +kernel
    have hValid : validUserWrite4Addr mem ctid = true := by decide +kernel
    have hCheck : futexKeyCheck USER_VA_LIMIT mem' ctid false false = .ok () := by decide +kernel
    dsimp only [tsChild, ms0]
    rw [hPartial]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hValid]; simp only [↓reduceIte]
    rw [hCheck]
    refine ⟨[1], fun _ => tsParent.sve, by decide, by decide, ?_, ?_⟩
    · intro wt hwt; simp at hwt; subst hwt
      exact ⟨by decide, tsParent, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hc : (ms0.toThreadSingle tsChild).readReg64 Reg.x0 &&& 0xff#64 = 0#64 := by decide
      rw [hc]

/-- MT-F3: Shared `FUTEX_WAIT` (`!FUTEX_PRIVATE_FLAG`) on a `PROT_READ` page traps fail-closed via
    `futexKeyCheck` (`"unmodeled shared futex on non-writable memory"`). -/
public theorem mtFutexStep_shared_wait_prot_read_traps :
    let uaddr := 0x10000#64
    let memRo : Memory :=
      { cells := fun a =>
          if 0x10000 ≤ a.toNat ∧ a.toNat < 0x11000 then some (some (Perm.ro, {}), 0#8) else none }
    let tsWaitRo : ThreadState :=
      { regs := ((((RegFile.empty.write 0#5 uaddr).write 1#5 (FUTEX_WAIT.zeroExtend 64)).write
          2#5 0#64).write 3#5 0#64).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let ms0 : MtState :=
      { shared := { mem := memRo }, threads := fun t => if t == 1 then some tsWaitRo else none }
    ∀ ms', MtFutexStep ms0 1 tsWaitRo ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled shared futex on non-writable memory") := by
  intro uaddr memRo tsWaitRo ms0 ms' h
  unfold MtFutexStep at h
  rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
  rcases h with ⟨_, _, _, hms'⟩
  rw [ite_eq_right (by decide),
    futexKeyCheck_shared_ro_trap (by decide) rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at hms'
  rw [hms']; rfl

/-- MT-F4: `FUTEX_WAKE_PRIVATE` cannot wake a shared `FUTEX_WAIT` waiter (`futexPrivate = false`),
    and shared `FUTEX_WAKE` cannot wake a private `FUTEX_WAIT_PRIVATE` waiter (`futexPrivate = true`). -/
public theorem mtFutexStep_private_shared_isolation :
    let uaddr := 0x10000#64
    let mem : Memory := oneRwPageMem.writeBytes uaddr (leBytes32 5#32)
    let tsWaitShared : ThreadState :=
      { regs := RegFile.empty, pc := 0x400000#64, futexWait := some uaddr,
        futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := false }
    let tsWaitPriv : ThreadState :=
      { tsWaitShared with futexPrivate := true }
    let mkWake (op : BitVec 32) : ThreadState :=
      { regs := (((RegFile.empty.write 0#5 uaddr).write 1#5 (op.zeroExtend 64)).write
          2#5 1#64).write 8#5 SYS_FUTEX
        pc := 0x400000#64 }
    let tsWakePriv := mkWake FUTEX_WAKE_PRIVATE
    let tsWakeShared := mkWake FUTEX_WAKE
    let msPrivWakeShared : MtState :=
      { shared := { mem := mem }
        threads := fun t => if t == 1 then some tsWaitShared else if t == 2 then some tsWakePriv else none }
    let msSharedWakePriv : MtState :=
      { shared := { mem := mem }
        threads := fun t => if t == 1 then some tsWaitPriv else if t == 2 then some tsWakeShared else none }
    (∀ ms', MtFutexStep msPrivWakeShared 2 tsWakePriv ms' →
      (ms'.threads 2).map (·.regs.read 0#5) = some 0#64 ∧
      (ms'.threads 1).map (·.futexWait) = some (some uaddr)) ∧
    (∀ ms', MtFutexStep msSharedWakePriv 2 tsWakeShared ms' →
      (ms'.threads 2).map (·.regs.read 0#5) = some 0#64 ∧
      (ms'.threads 1).map (·.futexWait) = some (some uaddr)) := by
  intro uaddr mem tsWaitShared tsWaitPriv mkWake tsWakePriv tsWakeShared msPrivWakeShared msSharedWakePriv
  refine ⟨?_, ?_⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, h⟩
    rw [ite_eq_right (by decide), futexKeyCheck_priv_ok (by decide) (by decide) (by decide)] at h
    rcases h with ⟨woken, _, _, _, hwoken, hms'⟩
    cases woken with
    | nil => rw [hms']; exact ⟨rfl, rfl⟩
    | cons wt _ =>
      rcases hwoken wt (by simp) with ⟨wts, hth, _, hwait, hpriv, _, _, _⟩
      by_cases h1 : wt = 1
      · subst h1; simp [msPrivWakeShared] at hth; subst hth; exact absurd hpriv (by decide)
      · by_cases h2 : wt = 2
        · subst h2; simp [msPrivWakeShared, tsWakePriv, mkWake] at hth; subst hth; simp at hwait
        · simp [msPrivWakeShared, h1, h2] at hth
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, _, h⟩
    rw [ite_eq_right (by decide),
      futexKeyCheck_shared_ok (by decide) (by decide) (by decide) (by decide +kernel)] at h
    rcases h with ⟨woken, _, _, _, hwoken, hms'⟩
    cases woken with
    | nil => rw [hms']; exact ⟨rfl, rfl⟩
    | cons wt _ =>
      rcases hwoken wt (by simp) with ⟨wts, hth, _, hwait, hpriv, _, _, _⟩
      by_cases h1 : wt = 1
      · subst h1; simp [msSharedWakePriv] at hth; subst hth; exact absurd hpriv (by decide)
      · by_cases h2 : wt = 2
        · subst h2; simp [msSharedWakePriv, tsWakeShared, mkWake] at hth; subst hth; simp at hwait
        · simp [msSharedWakePriv, h1, h2] at hth

end Arm64.Testing.Regression.MtSemantics
