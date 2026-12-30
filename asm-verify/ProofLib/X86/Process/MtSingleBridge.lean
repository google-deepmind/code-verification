/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process.Semantics

/-!
# Single-Thread to `MtState` Soundness Bridge (`ProofLib.X86.Process.MtSingleBridge`)

- **Layer / Role**: Untrusted x86-64 process-adequacy bridge (`ProofLib.X86.Process`, depending
  solely on `X86.Trusted.Process.Semantics` with zero `Iris` or `Arm64` imports).
- **Purpose & Key Exports**:
  1. `singleThreadMs`: 1-thread `MtState` embedding of `s : X86.State` carrying thread `mainTid`'s
     optional `clearChildTid` address registered by `set_tid_address`.
  2. `SingleTerminatedOutcome`, `SingleProcessRunsTo`, `SingleProcessPartialRunsTo`: single-threaded
     counterparts over `X86.State` / `X86.Step` used internally by `ProofLib.X86.Core.Model` and
     `ProofLib.X86.Logic.Core`.
  3. `mtStepReachesTrace_of_singleThread` and `processRunsTo_of_singleThread`: soundness bridge
     lifting single-threaded `X86.StepReachesTrace` proofs into unified multi-threaded
     `MtStepReachesTrace` / `X86.Process.ProcessRunsTo prog (MtState.ofSingle s0)`.
-/

set_option autoImplicit false

public section

namespace X86.Process

open AsmCore AsmCore.Process X86

/-! ## 1. Single-Thread `MtState` Embedding & Single-Thread Outcome/Run Abbreviations -/

/-- Embed `s : X86.State` as a 1-thread `MtState` at `mainTid = 1` with `clearChildTid := ctid`. -/
@[expose] def singleThreadMs (s : X86.State) (ctid : Option (BitVec 64)) : MtState :=
  { MtState.ofSingle s with
    threads := fun t =>
      if t == mainTid then some { ThreadState.ofSingle s with clearChildTid := ctid } else none }

/-- Single-threaded termination predicate matching `ProcessTerminatedOutcome (MtState.ofSingle s)`. -/
@[expose] def SingleTerminatedOutcome (s : X86.State) (out : ProcessOutcome) : Prop :=
  (∃ code, s.status = .Exited code ∧ out = ProcessOutcome.ofOsState code s.os) ∨
  (∃ sig, s.status = .Signaled sig ∧ out = ProcessOutcome.ofOsSignal sig s.os)

/-- Single-threaded demonic total-correctness reachability over `X86.StepReachesTrace`. -/
@[expose] def SingleProcessRunsTo (prog : X86.Program) (s0 : X86.State)
    (post : ProcessOutcome → Prop)
    (oom : X86.State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List X86.Effect → Prop := fun _ _ => True) : Prop :=
  X86.StepReachesTrace prog (fun sf tr =>
    (∃ out, SingleTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
    (sf.status = .OutOfMemory ∧ oom sf)) s0 []

/-- Single-threaded step-safety / partial correctness over `X86.StepsTrace`. -/
@[expose] def SingleProcessPartialRunsTo (prog : X86.Program) (s0 : X86.State)
    (post : ProcessOutcome → Prop)
    (oom : X86.State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List X86.Effect → Prop := fun _ _ => True)
    (always : X86.State → List X86.Effect → Prop := fun _ _ => True) : Prop :=
  ∀ s' tr, X86.StepsTrace prog s0 s' tr →
    always s' tr ∧
    ((∃ out, SingleTerminatedOutcome s' out ∧ post out ∧ tracePost out tr) ∨
     (s'.status = .OutOfMemory ∧ oom s') ∨
     (s'.status = .Running ∧ ∃ s'', X86.Step prog s' s''))

/-! ## 2. Structural Properties of `singleThreadMs` -/

theorem singleThreadMs_none (s : X86.State) :
    singleThreadMs s none = MtState.ofSingle s := rfl

theorem singleThreadMs_procStatus (s : X86.State) (ctid : Option (BitVec 64)) :
    (singleThreadMs s ctid).procStatus = s.status := by
  cases h : s.status <;> simp [singleThreadMs, MtState.procStatus, MtState.ofSingle, SharedState.ofSingle, h]

theorem singleThreadMs_toLinuxOsState (s : X86.State) (ctid : Option (BitVec 64)) :
    (singleThreadMs s ctid).toLinuxOsState = s.os := rfl

theorem singleThreadMs_terminated_iff (s : X86.State) (ctid : Option (BitVec 64))
    (out : ProcessOutcome) :
    ProcessTerminatedOutcome (singleThreadMs s ctid) out ↔ SingleTerminatedOutcome s out := by
  simp only [ProcessTerminatedOutcome, AsmCore.Process.ProcessTerminatedOutcome, x86Machine,
    x86MachineFor, singleThreadMs_procStatus, singleThreadMs_toLinuxOsState, SingleTerminatedOutcome]

theorem singleThreadMs_toThreadSingle (s : X86.State) (ctid : Option (BitVec 64)) :
    (singleThreadMs s ctid).toThreadSingle { ThreadState.ofSingle s with clearChildTid := ctid } = s := rfl

theorem singleThreadMs_noOtherLiveThreads (s : X86.State) (ctid : Option (BitVec 64)) :
    (singleThreadMs s ctid).noOtherLiveThreads mainTid := by
  intro t ts hne ht
  simp only [singleThreadMs, beq_iff_eq, hne, ↓reduceIte] at ht; cases ht

theorem singleThreadMs_threads_some {s : X86.State} {ctid : Option (BitVec 64)}
    {tid : Tid} {ts : ThreadState}
    (h : (singleThreadMs s ctid).threads tid = some ts) :
    tid = mainTid ∧ ts = { ThreadState.ofSingle s with clearChildTid := ctid } := by
  simp only [singleThreadMs] at h
  by_cases heq : tid = mainTid
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  · simp only [beq_iff_eq, heq, ↓reduceIte] at h; exact nomatch h

theorem singleThreadMs_applyThreadSingle {s s' : X86.State} {ctid : Option (BitVec 64)}
    (hrun : s.status = .Running) :
    (singleThreadMs s ctid).applyThreadSingle mainTid
        { ThreadState.ofSingle s with clearChildTid := ctid } s' =
      singleThreadMs s' ctid := by
  ext : 1
  · simp only [singleThreadMs, MtState.applyThreadSingle, MtState.ofSingle, SharedState.ofSingle, hrun]
    rfl
  · funext t
    by_cases ht : t = mainTid
    · subst ht; rfl
    · simp only [singleThreadMs, MtState.applyThreadSingle, beq_iff_eq, ht, ↓reduceIte]

theorem singleThreadMs_setThread {s s' : X86.State} {ctid ctid' : Option (BitVec 64)}
    (hrun : s.status = .Running) (hrun' : s'.status = .Running)
    (hmem : s'.mem = s.mem) (hcpu : s'.cpu = s.cpu) (hos : s'.os = s.os) :
    (singleThreadMs s ctid).setThread mainTid
        { ThreadState.ofSingle s' with clearChildTid := ctid' } =
      singleThreadMs s' ctid' := by
  ext : 1
  · simp only [singleThreadMs, MtState.setThread, MtState.ofSingle, SharedState.ofSingle,
      hrun, hrun', hmem, hcpu, hos]
  · funext t
    by_cases ht : t = mainTid
    · subst ht; rfl
    · simp only [singleThreadMs, MtState.setThread, beq_iff_eq, ht, ↓reduceIte]

theorem mtStepEffects_singleThread (prog : X86.Program) (s s' : X86.State)
    (ctid ctid' : Option (BitVec 64)) :
    mtStepEffects prog (singleThreadMs s ctid) mainTid (singleThreadMs s' ctid') =
      X86.stepEffects prog s s' := by
  unfold mtStepEffects
  simp only [singleThreadMs, beq_self_eq_true, ↓reduceIte]
  change (match prog.fetchMem s.mem s.rip with
    | some (.syscall, _) =>
      match (SharedState.ofSingle s').groupExit, s'.status with
      | none, .Exited _ => _
      | _, _ => X86.stepEffects prog s s'
    | _ => X86.stepEffects prog s s') = X86.stepEffects prog s s'
  cases prog.fetchMem s.mem s.rip with
  | none => rfl
  | some p =>
    rcases p with ⟨inst, len⟩
    have hInner : (match (SharedState.ofSingle s').groupExit, s'.status with
        | none, .Exited _ =>
          let nr := s.readReg64 .rax; let a0 := s.readReg64 .rdi
          let clearEv := match ctid with
            | some c => (if validUserWrite4Addr s.mem c then [.memWrite c 4] else []) ++ [.varTime]
            | none => []
          if nr == __NR_exit then .pc s.rip :: .svcObs nr [a0] :: clearEv else [.pc s.rip, .varTime]
        | _, _ => X86.stepEffects prog s s') = X86.stepEffects prog s s' := by
      cases hst : s'.status <;> simp [SharedState.ofSingle, hst]
    split
    · exact hInner
    · rfl

/-! ## 3. Single-Step Simulation Between `X86.Step` and `MtStep` -/

private theorem wrapSvcState_mem_eq (s sRaw : X86.State) (hmem : sRaw.mem = s.mem) :
    wrapSvcState s sRaw = sRaw := by
  cases sRaw with
  | mk regs xmms vecHi kmasks rip rflags mxcsr fsBase gsBase mem status cpu os =>
    simp only at hmem; subst hmem; unfold wrapSvcState
    congr 1; congr 1; funext a
    cases hc : s.mem.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨opt, tag⟩
      cases opt with
      | none => rfl
      | some pv => rcases pv with ⟨p, v⟩; by_cases hf : p.frozen = true <;> simp [hf]

private theorem evalSvcRel_of_retVal {s : X86.State} {len : Nat}
    {retVal rcx' r11' : BitVec 64} {svc : X86.Syscall.SyscallRel}
    (hrun : s.status = .Running)
    (hsvc : svc (syscallPreState len s)
      (applySyscallResult (syscallPreState len s) (SyscallResult.retVal s.mem s.os retVal))) :
    evalSvcRel svc (syscallPreState len s)
      { s with regs := ((s.regs.set .rax retVal).set .rcx rcx').set .r11 r11'
               rip  := s.rip + BitVec.ofNat 64 len } := by
  refine ⟨_, rcx', r11', hsvc, ?_⟩
  rw [wrapSvcState_mem_eq (syscallPreState len s)
    (applySyscallResult (syscallPreState len s) (SyscallResult.retVal s.mem s.os retVal)) rfl]
  cases s; simp only at hrun; subst hrun; rfl

private theorem evalSvcRel_of_halt {s : X86.State} {len : Nat}
    {st : ExecStatus} {svc : X86.Syscall.SyscallRel}
    (hsvc : svc (syscallPreState len s)
      (applySyscallResult (syscallPreState len s) (SyscallResult.halt s.mem s.os st))) :
    evalSvcRel svc (syscallPreState len s) { s with status := st } := by
  refine ⟨_, s.regs.rcx, s.regs.r11, hsvc, ?_⟩
  rw [wrapSvcState_mem_eq (syscallPreState len s)
    (applySyscallResult (syscallPreState len s) (SyscallResult.halt s.mem s.os st)) rfl]
  cases s with | mk regs _ _ _ _ _ _ _ _ _ _ _ _ => cases regs; rfl

private theorem standard_at_nr {s s' : X86.State} (nr : BitVec 64) (h : s.readReg64 .rax = nr) :
    X86.Syscall.standard s s' ↔
      match Syscall.standardTable.find? (·.1 == nr) with
      | some (_, fn) => fn s s'
      | none => s' = s.setStatus (.Exception "unmodeled syscall") := by
  unfold Syscall.standard Syscall.dispatch; rw [h]; rfl

private theorem no_trap_from_next {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    {len : Nat} {msg : String}
    (hNoExc : ∀ sf tr' m, sf.status = .Exception m → ¬ done sf tr')
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.rip = some (.syscall, len))
    (hnext : ∀ s', X86.Step prog s s' → X86.StepReachesTrace prog done s' (tr ++ X86.stepEffects prog s s'))
    (htrap : prog.svc (syscallPreState len s) ((syscallPreState len s).setStatus (.Exception msg))) :
    False := by
  let s' := (((syscallPreState len s).setStatus (.Exception msg)).writeReg64 .rcx 0#64).writeReg64 .r11 0#64
  have hsvc : evalSvcRel prog.svc (syscallPreState len s) s' :=
    ⟨_, 0#64, 0#64, htrap, by
      rw [wrapSvcState_mem_eq (syscallPreState len s) ((syscallPreState len s).setStatus (.Exception msg)) rfl]⟩
  cases hnext s' (X86.Step.exec_svc hrun hfetch hsvc) with
  | here hdone => exact hNoExc s' _ msg rfl hdone
  | step hr _ _ => cases hr

private theorem singleThreadMs_setThread_syscallRet {s : X86.State} {ctid ctid' : Option (BitVec 64)}
    {retVal rcx' r11' : BitVec 64} {len : Nat} (hrun : s.status = .Running) :
    (singleThreadMs s ctid).setThread mainTid
        { ({ ThreadState.ofSingle s with clearChildTid := ctid }.syscallRet retVal
            (s.rip + BitVec.ofNat 64 len) rcx' r11') with clearChildTid := ctid' } =
      singleThreadMs { s with regs := ((s.regs.set .rax retVal).set .rcx rcx').set .r11 r11'
                              rip  := s.rip + BitVec.ofNat 64 len } ctid' :=
  singleThreadMs_setThread (s' := { s with regs := ((s.regs.set .rax retVal).set .rcx rcx').set .r11 r11'
                                           rip  := s.rip + BitVec.ofNat 64 len }) hrun hrun rfl rfl rfl

private theorem singleThreadMs_exit_eq (s : X86.State) (ctid : Option (BitVec 64)) (code : BitVec 64) :
    { singleThreadMs s ctid with
      shared := { (singleThreadMs s ctid).shared with groupExit := some (.Exited code) }
      threads := fun t => if t == mainTid then
        some { ThreadState.ofSingle s with clearChildTid := ctid, status := .Exited code, futexWait := none }
        else (singleThreadMs s ctid).threads t } =
      singleThreadMs { s with status := .Exited code } ctid := by
  ext : 1
  · rfl
  · funext t; by_cases ht : t = mainTid <;> simp [ht, singleThreadMs, ThreadState.ofSingle]

private theorem mtFutex_singleThread_sim {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    {ctid : Option (BitVec 64)} {len : Nat}
    (hSvc : prog.svc = X86.Syscall.standard)
    (hNoExc : ∀ sf tr' m, sf.status = .Exception m → ¬ done sf tr')
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.rip = some (.syscall, len))
    (hnr : s.readReg64 .rax = __NR_futex)
    (hnext : ∀ s', X86.Step prog s s' → X86.StepReachesTrace prog done s' (tr ++ X86.stepEffects prog s s')) :
    (∃ ms', MtFutexStep (singleThreadMs s ctid) mainTid
        { ThreadState.ofSingle s with clearChildTid := ctid } len ms') ∧
    (∀ ms', MtFutexStep (singleThreadMs s ctid) mainTid
        { ThreadState.ofSingle s with clearChildTid := ctid } len ms' →
      ∃ s', X86.Step prog s s' ∧ ms' = singleThreadMs s' ctid) := by
  have hFutexSvc : ∀ sRaw, prog.svc (syscallPreState len s) sRaw ↔
      sRaw = applySyscallResult (syscallPreState len s)
        (AsmCore.execFutex x86Abi (x86Args s) s.mem s.os) := fun sRaw => by
    rw [hSvc]; exact standard_at_nr (s := syscallPreState len s) __NR_futex hnr
  have trapFutex : ∀ msg,
      AsmCore.execFutex x86Abi (x86Args s) s.mem s.os = SyscallResult.trap s.mem s.os msg → False :=
    fun msg heq => no_trap_from_next (msg := msg) hNoExc hrun hfetch hnext (by rw [hFutexSvc, heq]; rfl)
  have mkRet : ∀ (retVal rcx' r11' : BitVec 64),
      AsmCore.execFutex x86Abi (x86Args s) s.mem s.os = SyscallResult.retVal s.mem s.os retVal →
      ∃ s', X86.Step prog s s' ∧
        (singleThreadMs s ctid).setThread mainTid
          ({ ThreadState.ofSingle s with clearChildTid := ctid }.syscallRet retVal
            (s.rip + BitVec.ofNat 64 len) rcx' r11') = singleThreadMs s' ctid := fun retVal rcx' r11' heq =>
    ⟨_, X86.Step.exec_svc hrun hfetch (evalSvcRel_of_retVal hrun ((hFutexSvc _).mpr (by rw [heq]))),
      singleThreadMs_setThread_syscallRet hrun⟩
  unfold MtFutexStep; dsimp only [singleThreadMs_toThreadSingle]
  let uaddr := s.readReg64 .rdi; let op := (s.readReg64 .rsi).truncate 32; let cmd := op &&& 0xffffff7f#32
  by_cases hWake : cmd = FUTEX_WAKE
  · have hNotWait : (cmd == FUTEX_WAIT) = false := by rw [hWake]; decide
    have hNotBitset : ((cmd &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by rw [hWake]; decide
    have hNotWakeBitset : (cmd == FUTEX_WAKE_BITSET) = false := by rw [hWake]; decide
    have hIsWake : (cmd == FUTEX_WAKE) = true := by rw [hWake]; decide
    have hNotNeWake : (cmd != FUTEX_WAKE) = false := by rw [hWake]; decide
    simp only [show ((s.readReg64 .rsi).truncate 32 &&& 0xffffff7f#32 == FUTEX_WAIT) = false from hNotWait,
      show (((s.readReg64 .rsi).truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32 == FUTEX_WAIT_BITSET) = false from hNotBitset,
      show ((s.readReg64 .rsi).truncate 32 &&& 0xffffff7f#32 == FUTEX_WAKE_BITSET) = false from hNotWakeBitset,
      show ((s.readReg64 .rsi).truncate 32 &&& 0xffffff7f#32 == FUTEX_WAKE) = true from hIsWake,
      Bool.false_or, Bool.true_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, futexKeyCheck]
    have hExecWake : AsmCore.execFutex x86Abi (x86Args s) s.mem s.os =
        if uaddr.toNat % 4 != 0 then SyscallResult.retVal s.mem s.os (-EINVAL)
        else if !decide (uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat) then SyscallResult.retVal s.mem s.os EFAULT_RET
        else if (op &&& FUTEX_PRIVATE_FLAG) != 0#32 || s.mem.canWrite uaddr 4 then SyscallResult.retVal s.mem s.os 0#64
        else if !s.mem.allPerm (·.r) uaddr 4 then SyscallResult.retVal s.mem s.os EFAULT_RET
        else SyscallResult.trap s.mem s.os "unmodeled shared futex on non-writable memory" := by
      unfold AsmCore.execFutex x86Args x86Abi; dsimp only
      rw [show ((s.readReg64 .rsi).truncate 32 &&& 0xffffff7f#32 != FUTEX_WAKE) = false from hNotNeWake]; rfl
    by_cases hAlign : (uaddr.toNat % 4 != 0) = true
    · simp only [show ((s.readReg64 .rdi).toNat % 4 != 0) = true from hAlign, ↓reduceIte]
      exact ⟨⟨_, 0#64, 0#64, rfl⟩, fun _ ⟨rcx', r11', hms'⟩ =>
        hms' ▸ mkRet (-EINVAL) rcx' r11' (by rw [hExecWake]; simp only [hAlign, ↓reduceIte])⟩
    · simp only [show ((s.readReg64 .rdi).toNat % 4 != 0) = false from Bool.eq_false_iff.mpr hAlign,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hVa : (!decide (uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)) = true
      · simp only [show (!decide ((s.readReg64 .rdi).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)) = true from hVa, ↓reduceIte]
        exact ⟨⟨_, 0#64, 0#64, rfl⟩, fun _ ⟨rcx', r11', hms'⟩ =>
          hms' ▸ mkRet EFAULT_RET rcx' r11' (by rw [hExecWake]; simp only [hAlign, hVa, Bool.false_eq_true, ↓reduceIte])⟩
      · simp only [show (!decide ((s.readReg64 .rdi).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)) = false from Bool.eq_false_iff.mpr hVa,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hPriv : (((op &&& FUTEX_PRIVATE_FLAG) != 0#32) || s.mem.canWrite uaddr 4) = true
        · simp only [show (((s.readReg64 .rsi).truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32 ||
              (singleThreadMs s ctid).shared.mem.canWrite (s.readReg64 .rdi) 4) = true from hPriv, ↓reduceIte]
          refine ⟨⟨_, 0#64, 0#64, [], fun _ => 0#64, fun _ => 0#64, List.nodup_nil,
            Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h), rfl⟩, ?_⟩
          rintro ms' ⟨rcx', r11', woken, _, _, _, _, hwait, rfl⟩
          have hwNil : woken = [] := by
            cases woken with
            | nil => rfl
            | cons wt _ =>
              obtain ⟨_, hm, _, hfw, _⟩ := hwait wt List.mem_cons_self
              obtain ⟨_, hts⟩ := singleThreadMs_threads_some hm; rw [hts] at hfw; cases hfw
          subst hwNil
          obtain ⟨s', hstep, hms⟩ :=
            mkRet 0#64 rcx' r11' (by rw [hExecWake]; simp only [hAlign, hVa, hPriv, Bool.false_eq_true, ↓reduceIte])
          refine ⟨s', hstep, ?_⟩; rw [← hms]
          ext : 1
          · rfl
          · funext t; by_cases ht : t = mainTid
            · subst ht; rfl
            · simp only [MtState.setThread, beq_iff_eq, ht, List.not_mem_nil, ↓reduceIte]
        · simp only [show (((s.readReg64 .rsi).truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32 ||
              (singleThreadMs s ctid).shared.mem.canWrite (s.readReg64 .rdi) 4) = false from Bool.eq_false_iff.mpr hPriv,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hRd : (!s.mem.allPerm (·.r) uaddr 4) = true
          · simp only [show (!(singleThreadMs s ctid).shared.mem.allPerm (·.r) (s.readReg64 .rdi) 4) = true from hRd, ↓reduceIte]
            exact ⟨⟨_, 0#64, 0#64, rfl⟩, fun _ ⟨rcx', r11', hms'⟩ =>
              hms' ▸ mkRet EFAULT_RET rcx' r11' (by rw [hExecWake]; simp only [hAlign, hVa, hPriv, hRd, Bool.false_eq_true, ↓reduceIte])⟩
          · exact False.elim (trapFutex _ (by rw [hExecWake]; simp only [hAlign, hVa, hPriv, hRd, Bool.false_eq_true, ↓reduceIte]; rfl))
  · exact False.elim (trapFutex "unmodeled futex op" (by
      unfold AsmCore.execFutex x86Args x86Abi; dsimp only
      have hNe : ((s.readReg64 .rsi).truncate 32 &&& 0xffffff7f#32 != FUTEX_WAKE) = true := by
        simp only [bne_iff_ne]; exact hWake
      rw [hNe]; rfl))

private theorem mtSvc_singleThread_sim {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    {ctid : Option (BitVec 64)} {len : Nat}
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard)
    (hNoExc : ∀ sf tr' m, sf.status = .Exception m → ¬ done sf tr')
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.rip = some (.syscall, len))
    (hprog : ∃ s', X86.Step prog s s')
    (hnext : ∀ s', X86.Step prog s s' → X86.StepReachesTrace prog done s' (tr ++ X86.stepEffects prog s s')) :
    (∃ ms', MtSvcStep prog (singleThreadMs s ctid) mainTid
        { ThreadState.ofSingle s with clearChildTid := ctid } len ms') ∧
    (∀ ms', MtSvcStep prog (singleThreadMs s ctid) mainTid
        { ThreadState.ofSingle s with clearChildTid := ctid } len ms' →
      ∃ s' ctid', X86.Step prog s s' ∧ ms' = singleThreadMs s' ctid') := by
  have hExSvc : ∃ s', evalSvcRel prog.svc (syscallPreState len s) s' := by
    rcases hprog with ⟨s', hstep⟩
    cases hstep with
    | exec _ hf hns _ _ => rw [hfetch] at hf; injection hf with hp; exact absurd (congrArg Prod.fst hp).symm hns
    | exec_nondet _ hf hnd _ => rw [hfetch] at hf; injection hf with hp; injection hp with hi _; subst hi; cases hnd
    | exec_svc _ hf hsvc => rw [hfetch] at hf; injection hf with hp; have hl := congrArg Prod.snd hp; subst hl; exact ⟨s', hsvc⟩
    | halt_unmapped _ hf _ => rw [hfetch] at hf; cases hf
    | extern _ he _ => simp only [CpuProgram.fetchMem, he, Option.isSome_some, ↓reduceIte] at hfetch; cases hfetch
    | extern_fault _ he _ => simp only [CpuProgram.fetchMem, he, Option.isSome_some, ↓reduceIte] at hfetch; cases hfetch
  unfold MtSvcStep
  cases hth : prog.threading with
  | singleThread =>
    dsimp only [singleThreadMs_toThreadSingle]
    exact ⟨let ⟨s', hsvc⟩ := hExSvc; ⟨_, s', hsvc, rfl⟩,
      fun _ ⟨s', hsvc, heq⟩ => ⟨s', ctid, X86.Step.exec_svc hrun hfetch hsvc, heq.trans (singleThreadMs_applyThreadSingle hrun)⟩⟩
  | multiThread =>
    dsimp only [singleThreadMs_toThreadSingle]
    have hSvc : prog.svc = X86.Syscall.standard := hMode.resolve_left (by rw [hth]; decide)
    by_cases hClone : (s.readReg64 .rax == __NR_clone) = true
    · exact False.elim (no_trap_from_next hNoExc hrun hfetch hnext (by
        rw [hSvc]; exact (standard_at_nr (s := syscallPreState len s) __NR_clone (eq_of_beq hClone)).mpr rfl))
    · simp only [Bool.eq_false_iff.mpr hClone, Bool.false_eq_true, ↓reduceIte]
      by_cases hExit : (s.readReg64 .rax == __NR_exit) = true
      · simp only [hExit, ↓reduceIte]; unfold MtExitThreadStep; dsimp only [singleThreadMs_toThreadSingle]
        have hStep : X86.Step prog s { s with status := .Exited (s.readReg64 .rdi &&& 0xff#64) } :=
          X86.Step.exec_svc hrun hfetch (evalSvcRel_of_halt (by
            rw [hSvc]; exact (standard_at_nr (s := syscallPreState len s) __NR_exit (eq_of_beq hExit)).mpr rfl))
        refine ⟨⟨_, true, ⟨fun _ => singleThreadMs_noOtherLiveThreads s ctid, fun _ => rfl⟩,
          by simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact (singleThreadMs_exit_eq s ctid _).symm⟩, ?_⟩
        rintro ms' ⟨isLast, hLastIff, hms'⟩
        have hLast : isLast = true := hLastIff.mpr (singleThreadMs_noOtherLiveThreads s ctid); subst hLast
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
        exact ⟨_, ctid, hStep, hms'.trans (singleThreadMs_exit_eq s ctid _)⟩
      · simp only [Bool.eq_false_iff.mpr hExit, Bool.false_eq_true, ↓reduceIte]
        by_cases hExitGrp : (s.readReg64 .rax == __NR_exit_group) = true
        · simp only [hExitGrp, ↓reduceIte]; unfold MtExitGroupStep; dsimp only [singleThreadMs_toThreadSingle]
          have hStep : X86.Step prog s { s with status := .Exited (s.readReg64 .rdi &&& 0xff#64) } :=
            X86.Step.exec_svc hrun hfetch (evalSvcRel_of_halt (by
              rw [hSvc]; exact (standard_at_nr (s := syscallPreState len s) __NR_exit_group (eq_of_beq hExitGrp)).mpr rfl))
          exact ⟨⟨_, (singleThreadMs_exit_eq s ctid _).symm⟩,
            fun _ hms' => ⟨_, ctid, hStep, hms'.trans (singleThreadMs_exit_eq s ctid _)⟩⟩
        · simp only [Bool.eq_false_iff.mpr hExitGrp, Bool.false_eq_true, ↓reduceIte]
          by_cases hGettid : (s.readReg64 .rax == __NR_gettid) = true
          · simp only [hGettid, ↓reduceIte]
            exact ⟨⟨_, 0#64, 0#64, rfl⟩, fun _ ⟨rcx', r11', heq⟩ =>
              ⟨_, ctid, X86.Step.exec_svc hrun hfetch (evalSvcRel_of_retVal hrun (by
                rw [hSvc]; exact (standard_at_nr (s := syscallPreState len s) __NR_gettid (eq_of_beq hGettid)).mpr rfl)),
                heq.trans (singleThreadMs_setThread_syscallRet hrun)⟩⟩
          · simp only [Bool.eq_false_iff.mpr hGettid, Bool.false_eq_true, ↓reduceIte]
            by_cases hSetTid : (s.readReg64 .rax == __NR_set_tid_address) = true
            · simp only [hSetTid, ↓reduceIte]
              exact ⟨⟨_, 0#64, 0#64, rfl⟩, fun _ ⟨rcx', r11', heq⟩ =>
                ⟨_, if s.readReg64 .rdi == 0#64 then none else some (s.readReg64 .rdi), X86.Step.exec_svc hrun hfetch (evalSvcRel_of_retVal hrun (by
                  rw [hSvc]; exact (standard_at_nr (s := syscallPreState len s) __NR_set_tid_address (eq_of_beq hSetTid)).mpr rfl)),
                  heq.trans (singleThreadMs_setThread_syscallRet hrun)⟩⟩
            · simp only [Bool.eq_false_iff.mpr hSetTid, Bool.false_eq_true, ↓reduceIte]
              by_cases hYield : (s.readReg64 .rax == __NR_sched_yield) = true
              · simp only [hYield, ↓reduceIte]
                exact ⟨⟨_, 0#64, 0#64, rfl⟩, fun _ ⟨rcx', r11', heq⟩ =>
                  ⟨_, ctid, X86.Step.exec_svc hrun hfetch (evalSvcRel_of_retVal hrun (by
                    rw [hSvc]; exact (standard_at_nr (s := syscallPreState len s) __NR_sched_yield (eq_of_beq hYield)).mpr rfl)),
                    heq.trans (singleThreadMs_setThread_syscallRet hrun)⟩⟩
              · simp only [Bool.eq_false_iff.mpr hYield, Bool.false_eq_true, ↓reduceIte]
                by_cases hFutex : (s.readReg64 .rax == __NR_futex) = true
                · simp only [hFutex, ↓reduceIte]
                  have ⟨hFP, hFB⟩ := mtFutex_singleThread_sim (ctid := ctid) hSvc hNoExc hrun hfetch (eq_of_beq hFutex) hnext
                  exact ⟨hFP, fun ms' h => let ⟨s', hs, heq⟩ := hFB ms' h; ⟨s', ctid, hs, heq⟩⟩
                · simp only [Bool.eq_false_iff.mpr hFutex, Bool.false_eq_true, ↓reduceIte]
                  by_cases hSig : (s.readReg64 .rax == __NR_tkill || s.readReg64 .rax == __NR_tgkill ||
                      (s.readReg64 .rax == __NR_rt_sigaction && isMtRtSigactionSigabrtIgnFlush s)) = true
                  · simp only [hSig, ↓reduceIte]
                    refine ⟨let ⟨s', hsvc⟩ := hExSvc; ⟨_, Or.inl ⟨trivial, singleThreadMs_noOtherLiveThreads s ctid, s', hsvc, rfl⟩⟩, ?_⟩
                    rintro _ (⟨_, _, s', hsvc, rfl⟩ | ⟨hneg, _⟩)
                    · exact ⟨s', ctid, X86.Step.exec_svc hrun hfetch hsvc, singleThreadMs_applyThreadSingle hrun⟩
                    · exact False.elim (hneg ⟨trivial, singleThreadMs_noOtherLiveThreads s ctid⟩)
                  · simp only [Bool.eq_false_iff.mpr hSig, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨let ⟨s', hsvc⟩ := hExSvc; ⟨_, s', hsvc, rfl⟩,
                      fun _ ⟨s', hsvc, heq⟩ => ⟨s', ctid, X86.Step.exec_svc hrun hfetch hsvc, heq.trans (singleThreadMs_applyThreadSingle hrun)⟩⟩

/-! ## 4. Main Soundness Bridge (`mtStepReachesTrace_of_singleThread`, `processRunsTo_of_singleThread`) -/

/-- Lift any single-threaded `X86.StepReachesTrace` proof into unified multi-threaded
    `MtStepReachesTrace` on `singleThreadMs s ctid` (and at `ctid = none`, on `MtState.ofSingle s`). -/
theorem mtStepReachesTrace_of_singleThread {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop}
    {doneMt : MtState → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (hNoExt : ∀ pc, prog.externAt? pc = none)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard)
    (hNoExc : ∀ sf tr' msg, sf.status = .Exception msg → ¬ done sf tr')
    (hDone : ∀ sf tr' ctid, done sf tr' → doneMt (singleThreadMs sf ctid) tr')
    (hReach : X86.StepReachesTrace prog done s tr)
    (ctid : Option (BitVec 64) := none) :
    MtStepReachesTrace prog doneMt (singleThreadMs s ctid) tr := by
  induction hReach generalizing ctid with
  | @here s tr hdone => exact MtStepReachesTrace.here (hDone s tr ctid hdone)
  | @step s tr hrun hprog hnext ih =>
    have hProc : (singleThreadMs s ctid).shared.groupExit = none := by
      simp [singleThreadMs, MtState.ofSingle, SharedState.ofSingle, hrun]
    have hTid : (singleThreadMs s ctid).threads mainTid =
        some { ThreadState.ofSingle s with clearChildTid := ctid } := rfl
    have hRunMt : (singleThreadMs s ctid).procStatus = .Running := by rw [singleThreadMs_procStatus, hrun]
    have hMtProg : ∃ tid ms', MtStep prog (singleThreadMs s ctid) tid ms' := by
      have ⟨s', hstep⟩ := hprog
      cases hstep with
      | exec _ hf hns hdet hag => exact ⟨mainTid, _, MtStep.exec hProc hTid hrun rfl hf hns hdet hag⟩
      | exec_nondet _ hf hnd hhw => exact ⟨mainTid, _, MtStep.exec_nondet hProc hTid hrun rfl hf hnd hhw⟩
      | exec_svc _ hf _ =>
        obtain ⟨⟨ms0, hSvcProg⟩, _⟩ := mtSvc_singleThread_sim (ctid := ctid) hMode hNoExc hrun hf hprog hnext
        exact ⟨mainTid, ms0, MtStep.exec_svc hProc hTid hrun rfl hf hSvcProg⟩
      | halt_unmapped _ hf hext => exact ⟨mainTid, _, MtStep.halt_unmapped hProc hTid hrun rfl hf hext⟩
      | extern _ hext _ => rw [hNoExt] at hext; cases hext
      | extern_fault _ hext _ => rw [hNoExt] at hext; cases hext
    refine MtStepReachesTrace.step hRunMt hMtProg fun tid ms' hmt => ?_
    cases hmt with
    | exec _ ht _ _ hf hns hdet hag =>
      obtain ⟨rfl, rfl⟩ := singleThreadMs_threads_some ht
      rw [singleThreadMs_applyThreadSingle hrun, mtStepEffects_singleThread]
      exact ih _ (X86.Step.exec hrun hf hns hdet hag) ctid
    | exec_nondet _ ht _ _ hf hnd hhw =>
      obtain ⟨rfl, rfl⟩ := singleThreadMs_threads_some ht
      rw [singleThreadMs_applyThreadSingle hrun, mtStepEffects_singleThread]
      exact ih _ (X86.Step.exec_nondet hrun hf hnd hhw) ctid
    | exec_svc _ ht _ _ hf hsvc =>
      obtain ⟨rfl, rfl⟩ := singleThreadMs_threads_some ht
      obtain ⟨_, hSvcBack⟩ := mtSvc_singleThread_sim (ctid := ctid) hMode hNoExc hrun hf hprog hnext
      obtain ⟨s', ctid', hstep, rfl⟩ := hSvcBack ms' hsvc
      rw [mtStepEffects_singleThread]; exact ih s' hstep ctid'
    | halt_unmapped _ ht _ _ hf hext =>
      obtain ⟨rfl, rfl⟩ := singleThreadMs_threads_some ht
      rw [singleThreadMs_applyThreadSingle hrun, mtStepEffects_singleThread]
      exact ih { s with status := .Halted } (X86.Step.halt_unmapped hrun hf hext) ctid
    | futex_spurious_wake _ ht _ hwait => obtain ⟨_, rfl⟩ := singleThreadMs_threads_some ht; cases hwait
    | futex_deadlock_stutter _ ht _ hwait _ => obtain ⟨_, rfl⟩ := singleThreadMs_threads_some ht; cases hwait

/-- Lift `SingleProcessRunsTo` directly into unified `X86.Process.ProcessRunsTo` on
    `MtState.ofSingle s0`. -/
theorem processRunsTo_of_singleThread {prog : X86.Program} {s0 : X86.State}
    {post : ProcessOutcome → Prop}
    {oomSingle : X86.State → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List X86.Effect → Prop}
    (hNoExt : ∀ pc, prog.externAt? pc = none)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard)
    (hOom : ∀ sf ctid, sf.status = .OutOfMemory → oomSingle sf → oom (singleThreadMs sf ctid))
    (hReach : SingleProcessRunsTo prog s0 post oomSingle tracePost) :
    ProcessRunsTo prog (MtState.ofSingle s0) post oom tracePost := by
  refine mtStepReachesTrace_of_singleThread hNoExt hMode ?_ ?_ hReach none
  · intro sf _ msg hExc hdone
    rcases hdone with ⟨_, hterm, _, _⟩ | ⟨hoom, _⟩
    · rcases hterm with ⟨_, hex, _⟩ | ⟨_, hsig, _⟩
      · rw [hExc] at hex; cases hex
      · rw [hExc] at hsig; cases hsig
    · rw [hExc] at hoom; cases hoom
  · intro sf tr' ctid hdone
    rcases hdone with ⟨out, hterm, hpost, htr⟩ | ⟨hoom, hok⟩
    · exact Or.inl ⟨out, (singleThreadMs_terminated_iff sf ctid out).mpr hterm, hpost, htr⟩
    · exact Or.inr ⟨by dsimp only [x86Machine, x86MachineFor]; rw [singleThreadMs_procStatus, hoom],
        hOom sf ctid hoom hok⟩

end X86.Process

end
