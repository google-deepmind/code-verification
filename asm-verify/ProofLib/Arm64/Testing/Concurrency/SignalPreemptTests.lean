/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Process.Semantics
import Arm64.Trusted.Process.MtSignal
import Arm64.Trusted.Process.MtSemantics
import AsmCore.Linux.Env
import ProofLib.Arm64.Concurrent.Lib.SignalPreempt
import ProofLib.Arm64.Concurrent.Lib.SignalFrameRoundtrip
import ProofLib.Arm64.Concurrent.Lib.EnvModel
import ProofLib.Arm64.Core.MtSteps

/-!
# Asynchronous Signal Preemption, `rt_sigframe` Round-Trip, & Reactive `EnvModel` Unit Tests

Untrusted regression suite (`Role::Test`, private imports only, zero `sorry`/`axiom`/`bv_decide`):
1. `MtSigStateInvSigUrg` preservation across `execThreadPure`, `MtTgkillStep` (`SIGURG`),
   `MtDeliverSigStep`, `MtSigReturnStep`, `MtFutexSignalWakeStep`, and `MtEnvStep`.
2. `UserRegsEquiv` / `UserRegsEquivAt` / `MemPreservedOutside` / `PreemptObliviousPred`
   combinators (`X27` clobber independence and `[origSp - 8, ...)` framing).
3. `preempt_oblivious_partial_safety_lifting`, `preempt_oblivious_safety_of_lifting`, and
   `sigurg_handler_composition_lemma` instantiated on concrete toy handlers (both blocked no-op
   and `RET (X27)` preempting paths) under `Program.pureMem`.
4. `wpOneStep_tgkill_einval`, `wpOneStep_tgkill_probe_self`, and
   `wpOneStep_tgkill_sigurg_ignore_self` (with both `SIG_DFL` and `SIG_IGN`, plus framed
   `fragSigPending` lifted to `mtWp`).
5. Symbolic `SignalFrameRoundtrip` instantiation (universally quantified over `cpu : CpuProfile`,
   arbitrary POSIX `sig : BitVec 32`, and `fromShared : Bool`) for both exact `rt_sigreturn`
   and `pushCall` call-injection round-trips, plus memory framing.
6. `AsmCore.EnvModel.quiet` exact backward-compatibility equivalences (`mtOpenStep_quiet_iff`,
   `processRunsToWithEnv_quiet_iff`, `processPartialRunsToWithEnv_quiet_iff`,
   `elfRunsToWithEnv_quiet_iff`, `elfPartialRunsToWithEnv_quiet_noOom_iff`).
7. Reactive `AsmCore.EnvModel` combinators (`signalOnce`, causal `signalOnceAfter`,
   `signalSchedule`, `arbitraryTime`) and `MtEnvStep` / `monoNs` / `MtClockGettimeStep` tests.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Concurrency.SignalPreemptTests

open _root_.Arm64 _root_.Arm64.Process AsmCore
open ProofLib.Arm64.Concurrent.SignalPreempt
open ProofLib.Arm64.Concurrent.Lib
open AtomSep AtomSep.MtIris

/-! ## Section 0: Concrete Toy Machine States & Encoded Instructions -/

private def toyStackLo : BitVec 64 := 0x3f000#64
private def toyOrigSp : BitVec 64 := 0x40000#64
private def toyUserPc : BitVec 64 := 0x10000#64
private def toyHandlerPc : BitVec 64 := 0x20000#64
private def toyStubPc : BitVec 64 := 0x20100#64
private def toyTrampPc : BitVec 64 := 0x20200#64
private def toySafeAddr : BitVec 64 := 0x80000#64

private def bZeroWord : BitVec 32 := 0x14000000#32
private def bPlus100Word : BitVec 32 := 0x14000040#32
private def retX27Word : BitVec 32 := 0xd65f0360#32

private theorem dec_bZero : Arm64.decode bZeroWord = some (.b 0#64) := by decide
private theorem dec_bPlus100 : Arm64.decode bPlus100Word = some (.b 0x100#64) := by decide
private theorem dec_retX27 : Arm64.decode retX27Word = some (.ret (.gpr 27#5)) := by decide

private def wordByte (w : BitVec 32) (off : BitVec 64) : BitVec 8 :=
  if off == 0#64 then w.extractLsb' 0 8
  else if off == 1#64 then w.extractLsb' 8 8
  else if off == 2#64 then w.extractLsb' 16 8
  else w.extractLsb' 24 8

private def toyByteFn (handlerWord : BitVec 32) (a : BitVec 64) : BitVec 8 :=
  if BitVec.ule toyUserPc a && BitVec.ult a (toyUserPc + 4#64) then
    wordByte bZeroWord (a - toyUserPc)
  else if BitVec.ule toyHandlerPc a && BitVec.ult a (toyHandlerPc + 4#64) then
    wordByte handlerWord (a - toyHandlerPc)
  else if BitVec.ule toyStubPc a && BitVec.ult a (toyStubPc + 4#64) then
    wordByte retX27Word (a - toyStubPc)
  else if a == toyOrigSp - 8#64 then 0x55#8
  else if a == toySafeAddr then 0x42#8
  else 0#8

private def toyPermFn (a : BitVec 64) : Option Perm :=
  if (BitVec.ule toyUserPc a && BitVec.ult a (toyUserPc + 4#64)) ||
     (BitVec.ule toyHandlerPc a && BitVec.ult a (toyHandlerPc + 4#64)) ||
     (BitVec.ule toyStubPc a && BitVec.ult a (toyStubPc + 4#64)) then some Perm.rx
  else if BitVec.ule toyStackLo a && BitVec.ult a (toyOrigSp + 0x1000#64) then some Perm.rw
  else if a == toySafeAddr then some Perm.rw
  else none

private def toyCodeMem (handlerWord : BitVec 32) : Memory :=
  Mem.ofFn (toyByteFn handlerWord) toyPermFn

private def toyMem : Memory := toyCodeMem bZeroWord
private def toyPreemptMem : Memory := toyCodeMem bPlus100Word

private theorem fetchMem_toyMem_user :
    Program.pureMem.fetchMem toyMem toyUserPc = some (.b 0#64) := by
  have h1 : toyMem.canExec toyUserPc 4 = true := by
    simp only [toyMem, toyCodeMem, Mem.canExec, Mem.allPerm, Mem.perm, Mem.ofFn]
    decide
  have h2 : toyMem.read32 toyUserPc = bZeroWord := by
    simp only [toyMem, toyCodeMem, Mem.read32, Mem.read8, Mem.ofFn]
    decide
  rw [CpuProgram.fetchMem, ite_eq_right_iff.mpr (by intro h; exact absurd h (by decide)),
    h1, Bool.not_true, ite_eq_right_iff.mpr (by intro h; cases h), h2, dec_bZero]

private theorem fetchMem_toyPreemptMem_user :
    Program.pureMem.fetchMem toyPreemptMem toyUserPc = some (.b 0#64) := by
  have h1 : toyPreemptMem.canExec toyUserPc 4 = true := by
    simp only [toyPreemptMem, toyCodeMem, Mem.canExec, Mem.allPerm, Mem.perm, Mem.ofFn]
    decide
  have h2 : toyPreemptMem.read32 toyUserPc = bZeroWord := by
    simp only [toyPreemptMem, toyCodeMem, Mem.read32, Mem.read8, Mem.ofFn]
    decide
  rw [CpuProgram.fetchMem, ite_eq_right_iff.mpr (by intro h; exact absurd h (by decide)),
    h1, Bool.not_true, ite_eq_right_iff.mpr (by intro h; cases h), h2, dec_bZero]

private theorem fetchMem_toyMem_handler :
    Program.pureMem.fetchMem toyMem toyHandlerPc = some (.b 0#64) := by
  have h1 : toyMem.canExec toyHandlerPc 4 = true := by
    simp only [toyMem, toyCodeMem, Mem.canExec, Mem.allPerm, Mem.perm, Mem.ofFn]
    decide
  have h2 : toyMem.read32 toyHandlerPc = bZeroWord := by
    simp only [toyMem, toyCodeMem, Mem.read32, Mem.read8, Mem.ofFn]
    decide
  rw [CpuProgram.fetchMem, ite_eq_right_iff.mpr (by intro h; exact absurd h (by decide)),
    h1, Bool.not_true, ite_eq_right_iff.mpr (by intro h; cases h), h2, dec_bZero]

private theorem fetchMem_toyPreemptMem_handler :
    Program.pureMem.fetchMem toyPreemptMem toyHandlerPc = some (.b 0x100#64) := by
  have h1 : toyPreemptMem.canExec toyHandlerPc 4 = true := by
    simp only [toyPreemptMem, toyCodeMem, Mem.canExec, Mem.allPerm, Mem.perm, Mem.ofFn]
    decide
  have h2 : toyPreemptMem.read32 toyHandlerPc = bPlus100Word := by
    simp only [toyPreemptMem, toyCodeMem, Mem.read32, Mem.read8, Mem.ofFn]
    decide
  rw [CpuProgram.fetchMem, ite_eq_right_iff.mpr (by intro h; exact absurd h (by decide)),
    h1, Bool.not_true, ite_eq_right_iff.mpr (by intro h; cases h), h2, dec_bPlus100]

private theorem fetchMem_toyPreemptMem_stub :
    Program.pureMem.fetchMem toyPreemptMem toyStubPc = some (.ret (.gpr 27#5)) := by
  have h1 : toyPreemptMem.canExec toyStubPc 4 = true := by
    simp only [toyPreemptMem, toyCodeMem, Mem.canExec, Mem.allPerm, Mem.perm, Mem.ofFn]
    decide
  have h2 : toyPreemptMem.read32 toyStubPc = retX27Word := by
    simp only [toyPreemptMem, toyCodeMem, Mem.read32, Mem.read8, Mem.ofFn]
    decide
  rw [CpuProgram.fetchMem, ite_eq_right_iff.mpr (by intro h; exact absurd h (by decide)),
    h1, Bool.not_true, ite_eq_right_iff.mpr (by intro h; cases h), h2, dec_retX27]

private theorem fetchMem_eq_of_cells_eq {m₁ m₂ : Memory} {pc : BitVec 64}
    (h : ∀ i : Nat, i < 4 → m₂.cells (pc + BitVec.ofNat 64 i) = m₁.cells (pc + BitVec.ofNat 64 i)) :
    Program.pureMem.fetchMem m₂ pc = Program.pureMem.fetchMem m₁ pc := by
  have c0 : m₂.cells (pc + 0#64) = m₁.cells (pc + 0#64) := h 0 (by omega)
  have c0' : m₂.cells pc = m₁.cells pc := by simpa using c0
  have c1 : m₂.cells (pc + 1#64) = m₁.cells (pc + 1#64) := by simpa using h 1 (by omega)
  have c2 : m₂.cells (pc + 2#64) = m₁.cells (pc + 2#64) := by simpa using h 2 (by omega)
  have c3 : m₂.cells (pc + 3#64) = m₁.cells (pc + 3#64) := by simpa using h 3 (by omega)
  have c2' : m₂.cells (pc + 1#64 + 1#64) = m₁.cells (pc + 1#64 + 1#64) := by
    have heq : pc + 1#64 + 1#64 = pc + 2#64 := by bv_omega
    rw [heq]; exact c2
  have c3' : m₂.cells (pc + 1#64 + 1#64 + 1#64) = m₁.cells (pc + 1#64 + 1#64 + 1#64) := by
    have heq : pc + 1#64 + 1#64 + 1#64 = pc + 3#64 := by bv_omega
    rw [heq]; exact c3
  have hce : m₂.canExec pc 4 = m₁.canExec pc 4 := by
    simp only [Mem.canExec, Mem.allPerm, Mem.perm, c0', c1, c2', c3']
  have hr : m₂.read32 pc = m₁.read32 pc := by
    simp only [Mem.read32, Mem.read8, c0, c1, c2, c3]
  simp only [CpuProgram.fetchMem, hce, hr]

private theorem fetchState_pureMem_of_synced_icache {ms : MtState} {ts : ThreadState}
    (hic : ms.shared.icache = fun _ => .synced) :
    Program.pureMem.fetchState (ms.toThreadSingle ts) = Program.pureMem.fetchMem ms.shared.mem ts.pc := by
  simp [CpuProgram.fetchState, CpuState.allIcacheSynced, MtState.toThreadSingle, hic]

private def toyRegs : RegFile :=
  (((RegFile.empty.write 0#5 0x1111#64).write 27#5 0x2727#64).write 28#5 0x2828#64).write 29#5 (toyOrigSp - 8#64)

private def toyThread (pc : BitVec 64) (pend : BitVec 64 := 0#64)
    (fw : Option (BitVec 64) := none) : ThreadState :=
  { regs := toyRegs
    vregs := VRegFile.empty
    sp := toyOrigSp
    pc := pc
    pstate := PState.zero
    tpidrEl0 := 0x50000#64
    fpsr := 0#32
    fpcr := 0#32
    tbi0 := false
    dit := false
    exclFails := []
    sve := SveState.empty
    exclMon := none
    status := .Running
    sigAltStack := {}
    sigMask := 0#64
    sigPending := pend
    clearChildTid := none
    futexWait := fw
    futexBitset := FUTEX_BITSET_MATCH_ANY
    sigTrampolineDepth := 0 }

private def toySigUrgActions (handler : BitVec 64) : BitVec 32 → SigAction :=
  fun s => if s == LINUX_SIGURG then { handler := handler, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } else {}

private def toyShared (handler : BitVec 64 := toyHandlerPc) (mem : Memory := toyMem)
    (cpu : CpuProfile := CpuProfile.baseline) : SharedState :=
  { mem := mem
    brkStart := 0x90000#64
    brk := 0x90000#64
    fs := {}
    trace := []
    physMemAvail := 0x100000
    sigActions := toySigUrgActions handler
    rlimits := {}
    groupExit := none
    sharedSigPending := 0#64
    monoNs := none
    ioTrace := []
    icache := fun _ => .synced
    cpu := cpu }

private def toyTwoThreadState (ts1 ts2 : ThreadState) (handler : BitVec 64 := toyHandlerPc)
    (mem : Memory := toyMem) (cpu : CpuProfile := CpuProfile.baseline) : MtState :=
  { shared := toyShared handler mem cpu
    threads := fun t => if t == mainTid then some ts1 else if t == 2 then some ts2 else none }

private theorem toyTwoThreadState_inv {ts1 ts2 : ThreadState} {handler : BitVec 64} {mem : Memory}
    {cpu : CpuProfile}
    (hp1 : ts1.sigPending = 0#64) (hp2 : ts2.sigPending = 0#64) :
    MtSigStateInvSigUrg (toyTwoThreadState ts1 ts2 handler mem cpu) := by
  refine mtSigStateInvSigUrg_of_zero_pending rfl rfl fun t ts ht => ?_
  simp only [toyTwoThreadState] at ht
  split at ht
  · cases ht; exact hp1
  · split at ht
    · cases ht; exact hp2
    · cases ht

/-! ## Section 1: `MtSigStateInvSigUrg` Preservation Tests -/

/-- `execThreadPure` preserves `MtSigStateInvSigUrg` on a multi-threaded state for any `cpu`. -/
private theorem test_mtSigStateInvSigUrg_execThreadPure (cpu : CpuProfile) :
    let ts1 := toyThread toyUserPc
    let ts2 := toyThread toyUserPc
    let ms := toyTwoThreadState ts1 ts2 toyHandlerPc toyMem cpu
    MtSigStateInvSigUrg (execThreadPure ms mainTid ts1 .nop) := by
  intro ts1 ts2 ms
  exact mtSigStateInvSigUrg_execThreadPure .nop
    (by simp [ms, toyTwoThreadState])
    (toyTwoThreadState_inv rfl rfl)

/-- Concrete cross-thread `MtTgkillStep` queuing `SIGURG` onto thread `2` preserves
    `MtSigStateInvSigUrg` for any `cpu : CpuProfile`. -/
private theorem test_mtSigStateInvSigUrg_tgkill_sigurg (cpu : CpuProfile) :
    let regsSender :=
      (((toyRegs.write 0#5 (BitVec.ofNat 64 mainTid)).write 1#5 2#64).write 2#5
        (LINUX_SIGURG.zeroExtend 64)).write 8#5 SYS_TGKILL
    let ts1 := { toyThread toyUserPc with regs := regsSender }
    let ts2 := toyThread toyUserPc
    let ms := toyTwoThreadState ts1 ts2 toyHandlerPc toyMem cpu
    let ts1' := { ts1 with regs := regsSender.write 0#5 0#64, pc := toyUserPc + 4#64, exclMon := none }
    let ms' := (ms.setThread mainTid ts1').setThread 2 { ts2 with sigPending := ts2.sigPending ||| sigMaskBit LINUX_SIGURG }
    MtTgkillStep Program.pureMem ms mainTid ts1 ms' ∧ MtSigStateInvSigUrg ms' := by
  intro regsSender ts1 ts2 ms ts1' ms'
  have hstep : MtTgkillStep Program.pureMem ms mainTid ts1 ms' := by
    unfold MtTgkillStep
    have hr0 : (ts1.regs.read 0#5).truncate 32 = BitVec.ofNat 32 mainTid := by decide
    have hr1 : (ts1.regs.read 1#5).truncate 32 = 2#32 := by decide
    have hr2 : (ts1.regs.read 2#5).truncate 32 = LINUX_SIGURG := by decide
    have hts2 : ms.threads 2 = some ts2 := by simp [ms, toyTwoThreadState, mainTid]
    have hact : ms.shared.sigActions LINUX_SIGURG =
        { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } := by
      simp [ms, toyTwoThreadState, toyShared, toySigUrgActions]
    have hrun2 : (ts2.status != .Running) = false := by decide
    have hpos : ((2#32 : BitVec 32).sle 0#32 || (BitVec.ofNat 32 mainTid).sle 0#32) = false := by decide
    have hsigOk : (LINUX_SIGURG.slt 0#32 || decide (LINUX_SIGURG.toNat > 64)) = false := by decide
    have hsigNe0 : (LINUX_SIGURG == 0#32) = false := by decide
    have hsigNeAbrt : (LINUX_SIGURG == LINUX_SIGABRT) = false := by decide
    have hstd : isStdSig LINUX_SIGURG = true := by decide
    have hnotIgn : isSigIgnoredByAction LINUX_SIGURG
        { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } = false := by
      decide
    have h2nat : (2#32 : BitVec 32).toNat = 2 := rfl
    have h2ne1 : (2 == mainTid) = false := by decide
    simp only [hr0, hr1, hr2, hpos, h2nat, hts2, hrun2, hsigOk, hsigNe0, hsigNeAbrt, hstd, hact,
      hnotIgn, bne_self_eq_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte, h2ne1]
    exact ⟨ts1.sve, rfl, rfl, rfl⟩
  exact ⟨hstep, mtSigStateInvSigUrg_tgkill_sigurg (by simp [toyTwoThreadState])
    (toyTwoThreadState_inv rfl rfl) (Or.inl (by decide)) hstep⟩

private def toyDeliverTs1 : ThreadState := toyThread toyUserPc SIGURG_MASK
private def toyDeliverMs (cpu : CpuProfile := CpuProfile.baseline) : MtState :=
  toyTwoThreadState toyDeliverTs1 (toyThread toyUserPc) toyHandlerPc toyMem cpu

/-- `MtDeliverSigStep` preserves `MtSigStateInvSigUrg` on a pending-`SIGURG` two-thread state
    for arbitrary `m : Memory`, `cpu : CpuProfile`, and `sig : BitVec 32`. -/
private theorem test_mtSigStateInvSigUrg_deliverSig
    {m : Memory} {cpu : CpuProfile} {sig : BitVec 32} {ms' : MtState}
    (hstep : MtDeliverSigStep (toyTwoThreadState toyDeliverTs1 (toyThread toyUserPc) toyHandlerPc m cpu)
      mainTid toyDeliverTs1 sig ms') :
    MtSigStateInvSigUrg ms' := by
  let ms := toyTwoThreadState toyDeliverTs1 (toyThread toyUserPc) toyHandlerPc m cpu
  have hts : ms.threads mainTid = some toyDeliverTs1 := by
    simp [ms, toyTwoThreadState]
  have hinv : MtSigStateInvSigUrg ms := by
    refine ⟨rfl, by simp [ms, toyTwoThreadState, toyShared], fun t ts ht => ?_⟩
    simp only [ms, toyTwoThreadState] at ht
    split at ht
    · cases ht; exact ⟨by simp [toyDeliverTs1, toyThread]; decide, by simp [toyDeliverTs1, toyThread]; decide⟩
    · split at ht
      · cases ht; exact ⟨by simp [toyThread], by simp [toyThread]⟩
      · cases ht
  exact mtSigStateInvSigUrg_deliverSig (ms := ms) (ms' := ms') (tid := mainTid)
    (ts := toyDeliverTs1) (sig := sig) hts hinv hstep

private def toySigRetTs1 : ThreadState := toyThread toyTrampPc 0#64

/-- `MtSigReturnStep` preserves `MtSigStateInvSigUrg` for both `SVC rt_sigreturn` and trampoline return. -/
private theorem test_mtSigStateInvSigUrg_sigReturn
    {m : Memory} {cpu : CpuProfile} {fromTrampoline : Bool} {ms' : MtState}
    (hstep : MtSigReturnStep (toyTwoThreadState toySigRetTs1 (toyThread toyUserPc) toyHandlerPc m cpu)
      mainTid toySigRetTs1 ms' fromTrampoline) :
    MtSigStateInvSigUrg ms' := by
  let ms := toyTwoThreadState toySigRetTs1 (toyThread toyUserPc) toyHandlerPc m cpu
  have hts : ms.threads mainTid = some toySigRetTs1 := by simp [ms, toyTwoThreadState]
  have hinv : MtSigStateInvSigUrg ms :=
    toyTwoThreadState_inv (ts1 := toySigRetTs1) (ts2 := toyThread toyUserPc) rfl rfl
  have hnoAbrt : (toySigRetTs1.sigPending &&& SIGABRT_MASK) = 0#64 := by
    simp [toySigRetTs1, toyThread]
  exact mtSigStateInvSigUrg_sigReturn (ms := ms) (tid := mainTid) (ts := toySigRetTs1)
    hts hinv hnoAbrt hstep

/-- Concrete `MtFutexSignalWakeStep` waking a futex-blocked thread with `-EINTR` preserves
    `MtSigStateInvSigUrg` for any `cpu : CpuProfile`. -/
private theorem test_mtSigStateInvSigUrg_futexSignalWake (cpu : CpuProfile) :
    let ts1 := toyThread toyUserPc SIGURG_MASK (some 0x30000#64)
    let ts2 := toyThread toyUserPc
    let ms := toyTwoThreadState ts1 ts2 toyHandlerPc toyMem cpu
    let ts1' :=
      { ts1 with
        regs := ts1.regs.write 0#5 (-EINTR)
        pc := ts1.pc + 4#64
        exclMon := none
        futexWait := none }
    let ms' := ms.setThread mainTid ts1'
    MtFutexSignalWakeStep ms mainTid ts1 LINUX_SIGURG ms' ∧ MtSigStateInvSigUrg ms' := by
  intro ts1 ts2 ms ts1' ms'
  have hstep : MtFutexSignalWakeStep ms mainTid ts1 LINUX_SIGURG ms' :=
    ⟨ts1.sve, rfl, rfl, Or.inl rfl⟩
  have hinv : MtSigStateInvSigUrg ms := by
    refine ⟨rfl, by simp [ms, toyTwoThreadState, toyShared], fun t ts ht => ?_⟩
    simp only [ms, toyTwoThreadState] at ht
    split at ht
    · cases ht; exact ⟨by simp [ts1, toyThread]; decide, by simp [ts1, toyThread]; decide⟩
    · split at ht
      · cases ht; exact ⟨by simp [ts2, toyThread], by simp [ts2, toyThread]⟩
      · cases ht
  exact ⟨hstep, mtSigStateInvSigUrg_futexSignalWake (by simp [ms, toyTwoThreadState]) hinv hstep⟩

/-- `MtEnvStep` injecting `LINUX_SIGURG` or advancing `monoNs` preserves `MtSigStateInvSigUrg`. -/
private theorem test_mtSigStateInvSigUrg_envStep (cpu : CpuProfile) :
    let ms := toyTwoThreadState (toyThread toyUserPc) (toyThread toyUserPc) toyHandlerPc toyMem cpu
    let msSig := { ms with
      shared := { ms.shared with
        sharedSigPending := ms.shared.sharedSigPending ||| sigMaskBit LINUX_SIGURG
        ioTrace := ms.shared.ioTrace ++ [ExtEvent.extSignal LINUX_SIGURG none] } }
    let msTick := { ms with
      shared := { ms.shared with
        monoNs := some (ms.shared.monoNs.getD 0 + 500)
        ioTrace := ms.shared.ioTrace ++ [ExtEvent.extTick 500] } }
    MtSigStateInvSigUrg msSig ∧ MtSigStateInvSigUrg msTick := by
  intro ms msSig msTick
  have hinv : MtSigStateInvSigUrg ms := toyTwoThreadState_inv rfl rfl
  have hsig : MtEnvStep (.extSignal LINUX_SIGURG none) ms msSig := ⟨rfl, by decide, rfl⟩
  have htick : MtEnvStep (.extTick 500) ms msTick := ⟨rfl, rfl⟩
  exact ⟨mtSigStateInvSigUrg_envStep hinv (Or.inl ⟨none, rfl⟩) hsig,
    mtSigStateInvSigUrg_envStep hinv (Or.inr ⟨500, rfl⟩) htick⟩

/-! ## Section 2: `UserRegsEquiv`, `UserRegsEquivAt`, & `PreemptObliviousPred` Combinators -/

/-- Clobbering `X27` preserves `UserRegsEquiv` and `UserRegsEquivAt` while breaking `ExactUserRegs`. -/
private theorem test_userRegsEquiv_x27_independent :
    let ts₁ := toyThread toyUserPc
    let ts₂ := { ts₁ with regs := ts₁.regs.write 27#5 0xdeadbeef#64 }
    UserRegsEquiv ts₁ ts₂ ∧
    UserRegsEquivAt toyUserPc ts₁ ts₂ ∧
    UserRegsEquiv ts₂ ts₁ ∧
    ¬ ExactUserRegs ts₁ ts₂ := by
  intro ts₁ ts₂
  have heq : UserRegsEquiv ts₁ ts₂ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    simp [ts₂, RegFile.read, RegFile.write, hr]
  have hnotExact : ¬ ExactUserRegs ts₁ ts₂ := by
    intro h
    have h27 : ts₁.regs.read 27#5 = ts₂.regs.read 27#5 := by rw [h.2.2.2.2.2.2.2.2.2.2]
    have hne : ts₁.regs.read 27#5 ≠ ts₂.regs.read 27#5 := by decide
    exact hne h27
  exact ⟨heq, (userRegsEquiv_iff_at ts₁ ts₂).mp heq, userRegsEquiv_symm heq, hnotExact⟩

/-- Transitivity combinators for `UserRegsEquiv` and `UserRegsEquivAt`. -/
private theorem test_userRegsEquivAt_trans :
    let ts₁ := toyThread toyUserPc
    let ts₂ := { ts₁ with regs := ts₁.regs.write 27#5 0x1234#64 }
    let ts₃ := { ts₂ with pc := toyStubPc, regs := ts₂.regs.write 27#5 0x5678#64 }
    UserRegsEquivAt toyStubPc ts₁ ts₃ := by
  intro ts₁ ts₂ ts₃
  have h12 : UserRegsEquiv ts₁ ts₂ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    simp [ts₂, RegFile.read, RegFile.write, hr]
  have h23 : UserRegsEquivAt toyStubPc ts₂ ts₃ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    simp [ts₃, RegFile.read, RegFile.write, hr]
  exact userRegsEquivAt_trans_left h12 h23

private theorem toyMem_read8_origSpSub8 : toyMem.read8 (toyOrigSp - 8#64) = 0x55#8 := by
  simp only [toyMem, toyCodeMem, Mem.read8, Mem.ofFn]
  decide

private theorem toyPreemptMem_read8_origSpSub8 : toyPreemptMem.read8 (toyOrigSp - 8#64) = 0x55#8 := by
  simp only [toyPreemptMem, toyCodeMem, Mem.read8, Mem.ofFn]
  decide

/-- Scratch writes inside `[toyStackLo, toyOrigSp - 8)` preserve memory at and above
    `toyOrigSp - 8` (`MemPreservedOutside`) and transfer composite `PreemptObliviousPred`
    combinators across both `X27` clobber and downward stack spills. -/
private theorem test_preemptOblivious_combinators_and_framing :
    let ts₁ := toyThread toyUserPc
    let ts₂ := { ts₁ with regs := ts₁.regs.write 27#5 0xbeefcafe#64 }
    let m₁ := toyMem
    let m₂ := (m₁.write8 (toyOrigSp - 0x10#64) 0xaa#8).write8 (toyOrigSp - 0x18#64) 0xbb#8
    let P : ThreadState → Memory → Prop := fun ts m =>
      (ts.pc = toyUserPc ∧ ts.sp = toyOrigSp ∧ ts.regs.read 28#5 = 0x2828#64) ∧
      (ts.regs.read 0#5 = 0x1111#64) ∧
      (BitVec.ule (ts.sp - 8#64) (ts.regs.read 29#5) = true ∧ m.read8 (ts.regs.read 29#5) = 0x55#8) ∧
      (True ∨ False) ∧
      (ts.regs.read 0#5 = 0x1111#64 → ts.regs.read 28#5 = 0x2828#64)
    PreemptObliviousPred toyStackLo P ∧
    MemPreservedOutside toyStackLo (ts₁.sp - 8#64) m₁ m₂ ∧
    m₂.read8 (toyOrigSp - 8#64) = 0x55#8 ∧
    P ts₂ m₂ := by
  intro ts₁ ts₂ m₁ m₂ P
  have hP_fp : PreemptObliviousPred toyStackLo
      (fun ts m => BitVec.ule (ts.sp - 8#64) (ts.regs.read 29#5) = true ∧ m.read8 (ts.regs.read 29#5) = 0x55#8) :=
    preemptOblivious_mem_above_fp toyStackLo (Q := fun fp m => m.read8 fp = 0x55#8)
      fun fp ma mb hcells hread => by
        have hfpLe : BitVec.ule fp fp = true := by simp [BitVec.ule_eq_decide]
        have hc := hcells fp hfpLe
        simp only [Mem.read8, hc]; exact hread
  have hP : PreemptObliviousPred toyStackLo P :=
    preemptOblivious_and
      (preemptOblivious_pc_sp_r28 toyStackLo fun pc sp r28 => pc = toyUserPc ∧ sp = toyOrigSp ∧ r28 = 0x2828#64)
      (preemptOblivious_and
        (preemptOblivious_reg toyStackLo (r := 0#5) (by decide) (· = 0x1111#64))
        (preemptOblivious_and hP_fp
          (preemptOblivious_and
            (preemptOblivious_or (preemptOblivious_const toyStackLo True) (preemptOblivious_const toyStackLo False))
            (preemptOblivious_imp
              (preemptOblivious_reg toyStackLo (r := 0#5) (by decide) (· = 0x1111#64))
              (preemptOblivious_reg toyStackLo (r := 28#5) (by decide) (· = 0x2828#64))))))
  have hmem : MemPreservedOutside toyStackLo (ts₁.sp - 8#64) m₁ m₂ := by
    intro a hout
    have hne1 : a ≠ toyOrigSp - 0x10#64 := by
      intro h; subst h; apply hout; exact ⟨by decide, by decide⟩
    have hne2 : a ≠ toyOrigSp - 0x18#64 := by
      intro h; subst h; apply hout; exact ⟨by decide, by decide⟩
    simp [m₂, Mem.write8, hne1, hne2]
  have hframeRead : m₂.read8 (toyOrigSp - 8#64) = 0x55#8 := by
    rw [memPreservedOutside_read8 hmem (fun h => by
      have : BitVec.ult (toyOrigSp - 8#64) (ts₁.sp - 8#64) = false := by decide
      rw [this] at h; cases h.2)]
    exact toyMem_read8_origSpSub8
  have hreg : UserRegsEquiv ts₁ ts₂ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    simp [ts₂, RegFile.read, RegFile.write, hr]
  have hr29 : ts₁.regs.read 29#5 = toyOrigSp - 8#64 := by decide
  have hP1 : P ts₁ m₁ := by
    refine ⟨⟨rfl, rfl, by decide⟩, by decide,
      ⟨by rw [hr29]; decide, by rw [hr29]; exact toyMem_read8_origSpSub8⟩,
      Or.inl trivial, fun _ => by decide⟩
  exact ⟨hP, hmem, hframeRead, hP ts₁ ts₂ m₁ m₂ hreg hmem hP1⟩

/-! ## Section 3: Lifting & Handler-Composition Tests on Concrete Toy Handlers -/

private def toySafeInv (ms : MtState) : Prop :=
  MtSigStateInvSigUrg ms ∧
  ms.shared.icache = (fun _ => .synced) ∧
  ms.shared.sharedSigPending = 0#64 ∧
  ms.shared.mem.cells toySafeAddr = toyMem.cells toySafeAddr ∧
  Program.pureMem.fetchMem ms.shared.mem toyUserPc = some (.b 0#64) ∧
  Program.pureMem.fetchMem ms.shared.mem toyHandlerPc = some (.b 0#64)

private def toyCoopInv (ms : MtState) : Prop :=
  toySafeInv ms ∧
  ms.shared.groupExit = none ∧
  ms.shared.sigActions LINUX_SIGURG =
    { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } ∧
  ∀ t ts, ms.threads t = some ts →
    ts.pc = toyUserPc ∧ ts.status = .Running ∧ ts.futexWait = none ∧
    ts.sve.pendingMovprfx = none ∧
    (ts.sigPending &&& SIGABRT_MASK) = 0#64 ∧
    (t ≠ mainTid → ts.sigPending = 0#64) ∧
    ts.sp = toyOrigSp ∧ ts.sigAltStack = {}

private def toyHandlerInv (ms : MtState) : Prop :=
  toySafeInv ms ∧
  (ms.shared.groupExit = none →
    ∀ t ts, ms.threads t = some ts →
      (ts.pc = toyUserPc ∨ ts.pc = toyHandlerPc) ∧
      ts.status = .Running ∧ ts.futexWait = none ∧
      ts.sve.pendingMovprfx = none ∧
      ts.sigPending = 0#64)

private theorem execInst_b_rel (s : Arm64.State) (off : BitVec 64)
    (hmp : s.sve.pendingMovprfx = none) {s' : Arm64.State} :
    (execInst (.b off) s).Rel s' ↔ s' = s.setPC (s.pc + off) := by
  simp [execInst, execInstCore, execInstPure, hmp, ExecResult.Rel]

private theorem execInst_ret27_rel (s : Arm64.State)
    (hmp : s.sve.pendingMovprfx = none) {s' : Arm64.State} :
    (execInst (.ret (.gpr 27#5)) s).Rel s' ↔ s' = s.setPC (s.readReg64 (.gpr 27#5)) := by
  simp [execInst, execInstCore, execInstPure, hmp, ExecResult.Rel]

private theorem applyThreadExec_b_setPC_eq (ms : MtState) (tid : Tid) (ts : ThreadState)
    (off newPc : BitVec 64) (hrun : ts.status = .Running) :
    applyThreadExec ms tid ts (.b off) ((ms.toThreadSingle ts).setPC newPc) =
      ms.setThread tid { ts with pc := newPc, futexWait := none, futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := true } := by
  cases ms with
  | mk sh th =>
    cases sh with
    | mk sl ic cpu =>
      cases sl
      simp [applyThreadExec, instrMayWriteMem, MtState.applyThreadSingle, MtState.toThreadSingle,
        MtState.setThread, CpuState.setPC, hrun, AsmCore.Process.SharedLinuxState.updateFromLinuxOs,
        AsmCore.Process.SharedLinuxState.toLinuxOsState]; rfl

private theorem applyThreadExec_ret27_setPC_eq (ms : MtState) (tid : Tid) (ts : ThreadState)
    (newPc : BitVec 64) (hrun : ts.status = .Running) :
    applyThreadExec ms tid ts (.ret (.gpr 27#5)) ((ms.toThreadSingle ts).setPC newPc) =
      ms.setThread tid { ts with pc := newPc, futexWait := none, futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := true } := by
  cases ms with
  | mk sh th =>
    cases sh with
    | mk sl ic cpu =>
      cases sl
      simp [applyThreadExec, instrMayWriteMem, MtState.applyThreadSingle, MtState.toThreadSingle,
        MtState.setThread, CpuState.setPC, hrun, AsmCore.Process.SharedLinuxState.updateFromLinuxOs,
        AsmCore.Process.SharedLinuxState.toLinuxOsState]; rfl

private theorem toySafeInv_of_b0 {ms : MtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    (hts : ms.threads tid = some ts) (hrun : ts.status = .Running)
    (hmp : ts.sve.pendingMovprfx = none)
    (hexec : (execInst (.b 0#64) (ms.toThreadSingle ts)).Rel s')
    (hinv : toySafeInv ms) :
    toySafeInv (applyThreadExec ms tid ts (.b 0#64) s') := by
  have hs' : s' = (ms.toThreadSingle ts).setPC ts.pc := by
    have h := (execInst_b_rel (ms.toThreadSingle ts) 0#64 hmp).mp hexec
    simpa [MtState.toThreadSingle] using h
  subst hs'
  have happ := applyThreadExec_b_setPC_eq ms tid ts 0#64 ts.pc hrun
  refine ⟨mtSigStateInvSigUrg_applyThreadExec (.b 0#64) hts hinv.1 hexec, ?_, ?_, ?_, ?_, ?_⟩
  · rw [happ]; exact hinv.2.1
  · rw [happ]; exact hinv.2.2.1
  · rw [happ]; exact hinv.2.2.2.1
  · rw [happ]; exact hinv.2.2.2.2.1
  · rw [happ]; exact hinv.2.2.2.2.2

/-- Instantiates `preempt_oblivious_partial_safety_lifting` and `preempt_oblivious_safety_of_lifting`
    on `Program.pureMem` with real encoded AArch64 `.b 0#64` instructions at `toyUserPc` and
    `toyHandlerPc` for any `cpu : CpuProfile`, proving `toySafeInv` (`MtSigStateInvSigUrg` +
    preserved `toySafeAddr`) for every state reachable under arbitrary asynchronous
    `MtSteps Program.pureMem`. -/
private theorem test_preempt_oblivious_partial_safety_lifting
    {cpu : CpuProfile} {ms : MtState}
    (hsteps : MtSteps Program.pureMem (toyDeliverMs cpu) ms) :
    toySafeInv ms := by
  have hinit : toyCoopInv (toyDeliverMs cpu) := by
    refine ⟨⟨⟨rfl, by simp [toyDeliverMs, toyTwoThreadState, toyShared], fun t ts ht => ?_⟩, rfl, rfl, rfl, fetchMem_toyMem_user,
        fetchMem_toyMem_handler⟩, rfl,
      by simp [toyDeliverMs, toyTwoThreadState, toyShared, toySigUrgActions], fun t ts ht => ?_⟩
    · simp only [toyDeliverMs, toyTwoThreadState] at ht
      split at ht
      · cases ht; exact ⟨by decide, by decide⟩
      · split at ht
        · cases ht; exact ⟨by decide, by decide⟩
        · cases ht
    · simp only [toyDeliverMs, toyTwoThreadState] at ht
      split at ht
      · cases ht
        have htm : t = mainTid := beq_iff_eq.mp ‹_›
        exact ⟨rfl, rfl, rfl, rfl, by decide, fun hne => absurd htm hne, rfl, rfl⟩
      · split at ht
        · cases ht; exact ⟨rfl, rfl, rfl, rfl, by decide, fun _ => rfl, rfl, rfl⟩
        · cases ht
  have hpc_ne_sigret : toyUserPc ≠ KERNEL_RT_SIGRETURN_PC := by decide
  have hpcH_ne_sigret : toyHandlerPc ≠ KERNEL_RT_SIGRETURN_PC := by decide
  have h_coop : ∀ m tid m', toyCoopInv m → CoopMtStep Program.pureMem m tid m' → toyCoopInv m' := by
    intro m tid m' ⟨hsafe, hge, hact, hth⟩ ⟨hmt, hnotDeliv⟩
    cases hmt with
    | @exec _ ts inst s' _ hts hrun hawake hfet _ hexec =>
      obtain ⟨hpc, _, _, hmp, habrt, hother, hsp, hsas⟩ := hth tid ts hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      rw [hpc, hsafe.2.2.2.2.1] at hfet
      cases hfet
      have hs' : s' = (m.toThreadSingle ts).setPC ts.pc := by
        have h := (execInst_b_rel (m.toThreadSingle ts) 0#64 hmp).mp hexec
        simpa [MtState.toThreadSingle] using h
      have happ : applyThreadExec m tid ts (.b 0#64) s' =
          m.setThread tid { ts with pc := ts.pc, futexWait := none, futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := true } := by
        rw [hs']; exact applyThreadExec_b_setPC_eq m tid ts 0#64 ts.pc hrun
      refine ⟨toySafeInv_of_b0 hts hrun hmp hexec hsafe,
        by rw [happ]; exact hge,
        by rw [happ]; exact hact,
        fun t ts' ht' => ?_⟩
      rw [happ] at ht'
      simp only [MtState.setThread] at ht'
      by_cases ht : (t == tid) = true
      · simp only [ht, ↓reduceIte, Option.some.injEq] at ht'; subst ht'
        have heq : t = tid := beq_iff_eq.mp ht
        subst heq
        exact ⟨hpc, hrun, rfl, hmp, habrt, hother, hsp, hsas⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht'; exact hth t ts' ht'
    | exec_svc _ hts _ _ hfet _ _ =>
      obtain ⟨hpc, _, _, _, _, _, _, _⟩ := hth tid _ hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      simp [hpc, hsafe.2.2.2.2.1] at hfet
    | exec_svc_movprfx _ hts _ _ hfet _ =>
      obtain ⟨hpc, _, _, _, _, _, _, _⟩ := hth tid _ hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      simp [hpc, hsafe.2.2.2.2.1] at hfet
    | halt_unmapped _ hts _ _ _ hfet =>
      obtain ⟨hpc, _, _, _, _, _, _, _⟩ := hth tid _ hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      simp [hpc, hsafe.2.2.2.2.1] at hfet
    | futex_spurious_wake _ hts _ hw _ _ =>
      obtain ⟨_, _, haw, _, _, _, _, _⟩ := hth tid _ hts; rw [haw] at hw; cases hw
    | futex_deadlock_stutter _ hts _ hw _ _ =>
      obtain ⟨_, _, haw, _, _, _, _, _⟩ := hth tid _ hts; rw [haw] at hw; cases hw
    | deliver_sig hth' hge' hts hrun hawake hmp hsig hstep =>
      exact absurd ⟨hth', hge', _, _, hts, hrun, hawake, hmp, hsig, hstep⟩ hnotDeliv
    | exec_rt_sigreturn_trampoline _ _ hts _ _ _ hpc' _ =>
      obtain ⟨hpc, _, _, _, _, _, _, _⟩ := hth tid _ hts
      exact absurd (hpc.symm.trans hpc') hpc_ne_sigret
    | futex_signal_wake _ _ hts _ hw _ _ =>
      obtain ⟨_, _, haw, _, _, _, _, _⟩ := hth tid _ hts; rw [haw] at hw; cases hw
  have h_deliver : ∀ m tid m', toyCoopInv m → IsDeliverSigStep Program.pureMem m tid m' →
      toyCoopInv m' ∨ toyHandlerInv m' := by
    intro m tid m' ⟨hsafe, hge, hact, hth⟩ ⟨_, _, ts, sig, hts, hrun, hawake, hmp, hsig, hdeliv⟩
    right
    have hsigUrg : sig = LINUX_SIGURG := isDeliverableSig_eq_sigurg_of_inv hts hsafe.1 hsig
    subst hsigUrg
    have hinv' : MtSigStateInvSigUrg m' := mtSigStateInvSigUrg_deliverSig hts hsafe.1 hdeliv
    obtain ⟨hpc, _, _, _, habrt, hother, hsp, hsas⟩ := hth tid ts hts
    have htidMain : tid = mainTid := by
      by_cases h : tid = mainTid
      · exact h
      · unfold isDeliverableSig deliverableStdSigs at hsig
        rw [hother h, hsafe.2.2.1] at hsig
        simp at hsig
    subst htidMain
    unfold MtDeliverSigStep at hdeliv
    have hneKill : (LINUX_SIGURG == LINUX_SIGKILL) = false := by decide
    have hneStop : (LINUX_SIGURG == LINUX_SIGSTOP) = false := by decide
    have hndfl : (toyHandlerPc == SIG_DFL) = false := by decide
    have hnign : (toyHandlerPc == SIG_IGN) = false := by decide
    simp only [hneKill, hneStop, hact, hndfl, hnign, Bool.false_eq_true, ↓reduceIte] at hdeliv
    by_cases hcpu : cpuHasExtraSigFrameRecords m.shared.cpu = true
    · simp only [hcpu, ↓reduceIte] at hdeliv
      subst hdeliv
      exact ⟨⟨hinv', hsafe.2⟩, fun h => by simp at h⟩
    · have hcpuF : cpuHasExtraSigFrameRecords m.shared.cpu = false := Bool.eq_false_iff.mpr hcpu
      simp only [hcpuF, Bool.false_eq_true, ↓reduceIte] at hdeliv
      have hspTop :
          (if ((0#64 &&& SA_ONSTACK) != 0#64 && ts.sigAltStack.size != 0#64 &&
              !ts.sigAltStack.onSigStack ts.sp) = true
           then ts.sigAltStack.sp + ts.sigAltStack.size else ts.sp) = toyOrigSp := by
        simp [hsp]
      have hframeEq :
          (((if ((0#64 &&& SA_ONSTACK) != 0#64 && ts.sigAltStack.size != 0#64 &&
                !ts.sigAltStack.onSigStack ts.sp) = true
             then ts.sigAltStack.sp + ts.sigAltStack.size else ts.sp) - 16#64) &&& ~~~15#64) -
            BitVec.ofNat 64 RT_SIGFRAME_SIZE = 0x3eda0#64 := by
        rw [hspTop]; decide
      rw [hframeEq, hspTop] at hdeliv
      by_cases hok :
          (decide ((0x3eda0#64 : BitVec 64).toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
           decide ((0x3eda0#64 : BitVec 64).toNat ≤ toyOrigSp.toNat) &&
           m.shared.mem.canWrite 0x3eda0#64 RT_SIGFRAME_TOTAL_BYTES) = true
      · rw [hok] at hdeliv
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdeliv
        obtain ⟨sve', siPid, siUid, _, hmp', rfl⟩ := hdeliv
        have houtside : ∀ (a : BitVec 64), (a.toNat < 0x3eda0 ∨ 0x40000 ≤ a.toNat) →
            (writeRtSigFrame m.shared.mem 0x3eda0#64 LINUX_SIGURG
              { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } ts
              (!((ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64)) siPid siUid).cells a =
            m.shared.mem.cells a := by
          intro a ha
          have hpres := writeRtSigFrame_memPreservedOutside m.shared.mem 0x3eda0#64 LINUX_SIGURG
            { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } ts
            (!((ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64)) (by decide) siPid siUid
          apply hpres a
          rintro ⟨hlo, hhi⟩
          rw [BitVec.ule_eq_decide] at hlo
          rw [BitVec.ult_eq_decide] at hhi
          have h1 : (0x3eda0#64 : BitVec 64).toNat = 0x3eda0 := by decide
          have h2 : (0x3eda0#64 + BitVec.ofNat 64 RT_SIGFRAME_TOTAL_BYTES).toNat = 0x40000 := by decide
          rw [decide_eq_true_eq, h1] at hlo
          rw [decide_eq_true_eq, h2] at hhi
          omega
        have hsafeCell :
            (writeRtSigFrame m.shared.mem 0x3eda0#64 LINUX_SIGURG
              { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } ts
              (!((ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64)) siPid siUid).cells toySafeAddr =
            toyMem.cells toySafeAddr :=
          (houtside toySafeAddr (Or.inr (by decide))).trans hsafe.2.2.2.1
        have hfetchUser :
            Program.pureMem.fetchMem
              (writeRtSigFrame m.shared.mem 0x3eda0#64 LINUX_SIGURG
                { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } ts
                (!((ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64)) siPid siUid) toyUserPc =
            some (.b 0#64) := by
          rw [fetchMem_eq_of_cells_eq (m₁ := m.shared.mem) fun i hi => houtside _ (Or.inl (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : toyUserPc.toNat = 0x10000 := by decide
            omega))]
          exact hsafe.2.2.2.2.1
        have hfetchHandler :
            Program.pureMem.fetchMem
              (writeRtSigFrame m.shared.mem 0x3eda0#64 LINUX_SIGURG
                { handler := toyHandlerPc, flags := 0#64, restorer := toyTrampPc, mask := 0#64 } ts
                (!((ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64)) siPid siUid) toyHandlerPc =
            some (.b 0#64) := by
          rw [fetchMem_eq_of_cells_eq (m₁ := m.shared.mem) fun i hi => houtside _ (Or.inl (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : toyHandlerPc.toNat = 0x20000 := by decide
            omega))]
          exact hsafe.2.2.2.2.2
        have hsh0 : (if (ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64
            then m.shared.sharedSigPending else m.shared.sharedSigPending &&& ~~~sigMaskBit LINUX_SIGURG) = 0#64 := by
          rw [hsafe.2.2.1]; split <;> simp
        refine ⟨⟨hinv', hsafe.2.1, hsh0, hsafeCell, hfetchUser, hfetchHandler⟩, fun _ t ts' ht' => ?_⟩
        simp only [MtState.setThread] at ht'
        by_cases ht : (t == mainTid) = true
        · simp only [ht, ↓reduceIte, Option.some.injEq] at ht'; subst ht'
          have hbitUrg : sigMaskBit LINUX_SIGURG = SIGURG_MASK := by decide
          have hpend0 : (if (ts.sigPending &&& sigMaskBit LINUX_SIGURG) != 0#64
              then ts.sigPending &&& ~~~sigMaskBit LINUX_SIGURG else ts.sigPending) = 0#64 := by
            have hallow := (hsafe.1.2.2 mainTid ts hts).2
            rw [hbitUrg]
            split
            · apply BitVec.eq_of_getElem_eq; intro i hi
              have h1 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hallow
              have h2 := congrArg (fun bv : BitVec 64 => bv[i]'hi) habrt
              simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 ⊢
              cases hp : ts.sigPending[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all
            · next hnot =>
              have hzeroU : (ts.sigPending &&& SIGURG_MASK) = 0#64 := by
                simpa [bne_iff_ne] using hnot
              apply BitVec.eq_of_getElem_eq; intro i hi
              have h1 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hallow
              have h2 := congrArg (fun bv : BitVec 64 => bv[i]'hi) habrt
              have h3 := congrArg (fun bv : BitVec 64 => bv[i]'hi) hzeroU
              simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 h3 ⊢
              cases hp : ts.sigPending[i]'hi <;> cases ha : SIGABRT_MASK[i]'hi <;> cases hu : SIGURG_MASK[i]'hi <;> simp_all
          exact ⟨Or.inr rfl, hrun, hawake, hmp', hpend0⟩
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht'
          have hne : t ≠ mainTid := fun h => by simp [h] at ht
          unfold MtState.invalidateOtherMonitors at ht'
          simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht'
          cases hmt0 : m.threads t with
          | none => simp [hmt0] at ht'
          | some ts0 =>
            simp only [hmt0, Option.map_some, Option.some.injEq] at ht'
            subst ht'
            obtain ⟨hpc0, hrun0, haw0, hmp0, _, hother0, _, _⟩ := hth t ts0 hmt0
            exact ⟨Or.inl hpc0, hrun0, haw0, hmp0, hother0 hne⟩
      · have hokF :
            (decide ((0x3eda0#64 : BitVec 64).toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
             decide ((0x3eda0#64 : BitVec 64).toNat ≤ toyOrigSp.toNat) &&
             m.shared.mem.canWrite 0x3eda0#64 RT_SIGFRAME_TOTAL_BYTES) = false :=
          Bool.eq_false_iff.mpr hok
        rw [hokF] at hdeliv
        simp only [Bool.not_false, ↓reduceIte] at hdeliv
        subst hdeliv
        exact ⟨⟨hinv', by simp only [forceSigsegvState]; split <;> exact hsafe.2⟩,
          by simp only [forceSigsegvState]; split <;> intro h <;> simp at h⟩
  have h_handler : ∀ m tid m', toyHandlerInv m → MtStep Program.pureMem m tid m' →
      toyCoopInv m' ∨ toyHandlerInv m' := by
    intro m tid m' ⟨hsafe, hth⟩ hmt
    right
    cases hmt with
    | @exec _ ts inst s' hge hts hrun hawake hfet _ hexec =>
      obtain ⟨hpc, _, _, hmp, hpend⟩ := hth hge tid ts hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      have hbf : inst = Instr.b 0#64 := by
        rcases hpc with hpc | hpc
        · rw [hpc, hsafe.2.2.2.2.1] at hfet; cases hfet; rfl
        · rw [hpc, hsafe.2.2.2.2.2] at hfet; cases hfet; rfl
      subst hbf
      have hs' : s' = (m.toThreadSingle ts).setPC ts.pc := by
        have h := (execInst_b_rel (m.toThreadSingle ts) 0#64 hmp).mp hexec
        simpa [MtState.toThreadSingle] using h
      have happ : applyThreadExec m tid ts (.b 0#64) s' =
          m.setThread tid { ts with pc := ts.pc, futexWait := none, futexBitset := FUTEX_BITSET_MATCH_ANY, futexPrivate := true } := by
        rw [hs']; exact applyThreadExec_b_setPC_eq m tid ts 0#64 ts.pc hrun
      refine ⟨toySafeInv_of_b0 hts hrun hmp hexec hsafe, fun _ t ts' ht' => ?_⟩
      rw [happ] at ht'
      simp only [MtState.setThread] at ht'
      by_cases ht : (t == tid) = true
      · simp only [ht, ↓reduceIte, Option.some.injEq] at ht'; subst ht'
        exact ⟨hpc, hrun, rfl, hmp, hpend⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht'; exact hth hge t ts' ht'
    | exec_svc hge hts _ _ hfet _ _ =>
      obtain ⟨hpc, _, _, _, _⟩ := hth hge tid _ hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      rcases hpc with hpc | hpc
      · simp [hpc, hsafe.2.2.2.2.1] at hfet
      · simp [hpc, hsafe.2.2.2.2.2] at hfet
    | exec_svc_movprfx hge hts _ _ hfet _ =>
      obtain ⟨hpc, _, _, _, _⟩ := hth hge tid _ hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      rcases hpc with hpc | hpc
      · simp [hpc, hsafe.2.2.2.2.1] at hfet
      · simp [hpc, hsafe.2.2.2.2.2] at hfet
    | halt_unmapped hge hts _ _ _ hfet =>
      obtain ⟨hpc, _, _, _, _⟩ := hth hge tid _ hts
      rw [fetchState_pureMem_of_synced_icache hsafe.2.1] at hfet
      rcases hpc with hpc | hpc
      · simp [hpc, hsafe.2.2.2.2.1] at hfet
      · simp [hpc, hsafe.2.2.2.2.2] at hfet
    | futex_spurious_wake hge hts _ hw _ _ =>
      obtain ⟨_, _, haw, _, _⟩ := hth hge tid _ hts; rw [haw] at hw; cases hw
    | futex_deadlock_stutter hge hts _ hw _ _ =>
      obtain ⟨_, _, haw, _, _⟩ := hth hge tid _ hts; rw [haw] at hw; cases hw
    | deliver_sig _ hge hts _ _ _ hsig _ =>
      obtain ⟨_, _, _, _, hpend⟩ := hth hge tid _ hts
      unfold isDeliverableSig deliverableStdSigs at hsig
      rw [hpend, hsafe.2.2.1] at hsig; simp at hsig
    | exec_rt_sigreturn_trampoline _ hge hts _ _ _ hpc' _ =>
      obtain ⟨hpc, _, _, _, _⟩ := hth hge tid _ hts
      rcases hpc with hpc | hpc
      · exact absurd (hpc.symm.trans hpc') hpc_ne_sigret
      · exact absurd (hpc.symm.trans hpc') hpcH_ne_sigret
    | futex_signal_wake _ hge hts _ hw _ _ =>
      obtain ⟨_, _, haw, _, _⟩ := hth hge tid _ hts; rw [haw] at hw; cases hw
  exact preempt_oblivious_safety_of_lifting h_coop h_deliver h_handler
    (fun _ h => h.1) (fun _ h => h.1) hinit hsteps

/-- Instantiates `sigurg_handler_composition_lemma` on BOTH concrete toy handler paths under
    `Program.pureMem` for any `cpu : CpuProfile`:
    (a) blocked no-op handler (`BlockedSigUrgPath` with `ExactUserRegs`) and
    (b) preempting `RET (X27)` stub (`PreemptSigUrgPath` with `X27` clobbered and scratch writes
    in `[toyStackLo, toyOrigSp - 8)`). -/
private theorem test_sigurg_handler_composition_both_paths (cpu : CpuProfile) :
    let ts₀ := toyThread toyUserPc
    let m₀ := toyPreemptMem
    let P : ThreadState → Memory → Prop := fun ts m =>
      ts.pc = toyUserPc ∧ ts.sp = toyOrigSp ∧ ts.regs.read 28#5 = 0x2828#64 ∧
      m.read8 (toyOrigSp - 8#64) = 0x55#8
    let msBlocked₁ := toyTwoThreadState ts₀ (toyThread toyUserPc) toyHandlerPc m₀ cpu
    let mPreempt := (m₀.write8 (toyOrigSp - 0x10#64) 0xde#8).write8 (toyOrigSp - 0x18#64) 0xad#8
    let tsPatch := { ts₀ with pc := toyHandlerPc, regs := ts₀.regs.write 27#5 toyUserPc }
    let msPreempt₁ : MtState :=
      { shared := toyShared toyHandlerPc mPreempt cpu
        threads := fun t => if t == mainTid then some tsPatch else none }
    (∃ ms₂ ts₂, MtSteps Program.pureMem msBlocked₁ ms₂ ∧ ms₂.threads mainTid = some ts₂ ∧ P ts₂ ms₂.shared.mem) ∧
    (∃ ms₂ ts₂, MtSteps Program.pureMem msPreempt₁ ms₂ ∧ ms₂.threads mainTid = some ts₂ ∧ P ts₂ ms₂.shared.mem) := by
  intro ts₀ m₀ P msBlocked₁ mPreempt tsPatch msPreempt₁
  have hP : PreemptObliviousPred toyStackLo P := by
    intro ts₁ ts₂ m₁ m₂ hreg hmem ⟨hpc, hsp, hr28, hread⟩
    refine ⟨hreg.1.symm.trans hpc, hreg.2.1.symm.trans hsp,
      (hreg.2.2.2.2.2.2.2.2.2.2 28#5 (by decide)).symm.trans hr28, ?_⟩
    rw [← hsp] at hread ⊢
    rw [memPreservedOutside_read8 hmem (fun h => by
      have : BitVec.ult (ts₁.sp - 8#64) (ts₁.sp - 8#64) = false := by
        simp [BitVec.ult_eq_decide]
      rw [this] at h; cases h.2)]
    exact hread
  have hP₀ : P ts₀ m₀ := ⟨rfl, rfl, by decide, toyPreemptMem_read8_origSpSub8⟩
  -- (a) Blocked path
  have hBlockedPath : BlockedSigUrgPath Program.pureMem mainTid toyStackLo ts₀ m₀ msBlocked₁ := by
    let sB := (msBlocked₁.toThreadSingle ts₀).setPC (ts₀.pc + 0#64)
    have hstep : MtStep Program.pureMem msBlocked₁ mainTid (applyThreadExec msBlocked₁ mainTid ts₀ (.b 0#64) sB) :=
      MtStep.exec rfl (by simp [msBlocked₁, toyTwoThreadState]) rfl rfl
        (by rw [fetchState_pureMem_of_synced_icache rfl]; exact fetchMem_toyPreemptMem_user)
        (by intro h; cases h)
        ((execInst_b_rel (msBlocked₁.toThreadSingle ts₀) 0#64 rfl).mpr rfl)
    have happB : applyThreadExec msBlocked₁ mainTid ts₀ (.b 0#64) sB = msBlocked₁.setThread mainTid ts₀ := by
      have h := applyThreadExec_b_setPC_eq msBlocked₁ mainTid ts₀ 0#64 (ts₀.pc + 0#64) rfl
      simpa [sB, ts₀, toyThread] using h
    refine ⟨msBlocked₁, applyThreadExec msBlocked₁ mainTid ts₀ (.b 0#64) sB,
      ts₀, .refl msBlocked₁, hstep, ?_, exactUserRegs_of_eq rfl, ?_⟩
    · rw [happB]; simp [MtState.setThread]
    · rw [happB]; exact memPreservedOutside_refl toyStackLo (ts₀.sp - 8#64) m₀
  obtain ⟨msB₂, tsB₂, hBsteps, hBts, _, _, hBP⟩ :=
    sigurg_handler_composition_lemma hP hP₀ (Or.inl hBlockedPath)
  -- (b) Preempting `RET (X27)` path
  have hPreemptPath : PreemptSigUrgPath Program.pureMem mainTid toyStackLo ts₀ m₀ msPreempt₁ := by
    have hfetchH : Program.pureMem.fetchMem mPreempt toyHandlerPc = some (.b 0x100#64) := by
      rw [fetchMem_eq_of_cells_eq (m₁ := m₀) fun i hi => by
        have hne1 : toyHandlerPc + BitVec.ofNat 64 i ≠ toyOrigSp - 0x10#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          have h1 : toyHandlerPc.toNat = 0x20000 := by decide
          have h2 : (toyOrigSp - 0x10#64).toNat = 0x3fff0 := by decide
          omega
        have hne2 : toyHandlerPc + BitVec.ofNat 64 i ≠ toyOrigSp - 0x18#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          have h1 : toyHandlerPc.toNat = 0x20000 := by decide
          have h2 : (toyOrigSp - 0x18#64).toNat = 0x3ffe8 := by decide
          omega
        simp [mPreempt, Mem.write8, hne1, hne2]]
      exact fetchMem_toyPreemptMem_handler
    have hfetchS : Program.pureMem.fetchMem mPreempt toyStubPc = some (.ret (.gpr 27#5)) := by
      rw [fetchMem_eq_of_cells_eq (m₁ := m₀) fun i hi => by
        have hne1 : toyStubPc + BitVec.ofNat 64 i ≠ toyOrigSp - 0x10#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          have h1 : toyStubPc.toNat = 0x20100 := by decide
          have h2 : (toyOrigSp - 0x10#64).toNat = 0x3fff0 := by decide
          omega
        have hne2 : toyStubPc + BitVec.ofNat 64 i ≠ toyOrigSp - 0x18#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          have h1 : toyStubPc.toNat = 0x20100 := by decide
          have h2 : (toyOrigSp - 0x18#64).toNat = 0x3ffe8 := by decide
          omega
        simp [mPreempt, Mem.write8, hne1, hne2]]
      exact fetchMem_toyPreemptMem_stub
    let sStub := (msPreempt₁.toThreadSingle tsPatch).setPC (tsPatch.pc + 0x100#64)
    let msStub := applyThreadExec msPreempt₁ mainTid tsPatch (.b 0x100#64) sStub
    let tsStub := { tsPatch with pc := toyStubPc }
    have hmsStubEq : msStub = msPreempt₁.setThread mainTid tsStub := by
      dsimp only [msStub, sStub]
      rw [applyThreadExec_b_setPC_eq msPreempt₁ mainTid tsPatch 0x100#64 (tsPatch.pc + 0x100#64) rfl]
      have hpcCalc : toyHandlerPc + 0x100#64 = toyStubPc := by decide
      simp [tsStub, tsPatch, ts₀, toyThread, hpcCalc]
    have htsStub : msStub.threads mainTid = some tsStub := by
      rw [hmsStubEq]; simp [MtState.setThread]
    have hstepStub : MtStep Program.pureMem msPreempt₁ mainTid msStub :=
      MtStep.exec rfl (by simp [msPreempt₁]) rfl rfl
        (by rw [fetchState_pureMem_of_synced_icache rfl]; exact hfetchH)
        (by intro h; cases h)
        ((execInst_b_rel (msPreempt₁.toThreadSingle tsPatch) 0x100#64 rfl).mpr rfl)
    let sRet := (msStub.toThreadSingle tsStub).setPC ((msStub.toThreadSingle tsStub).readReg64 (.gpr 27#5))
    let msRet := applyThreadExec msStub mainTid tsStub (.ret (.gpr 27#5)) sRet
    let tsRet := { tsStub with pc := toyUserPc }
    have hstepRet : MtStep Program.pureMem msStub mainTid msRet :=
      MtStep.exec (by rw [hmsStubEq]; rfl) htsStub rfl rfl
        (by rw [fetchState_pureMem_of_synced_icache (by rw [hmsStubEq]; rfl)]; rw [hmsStubEq]; exact hfetchS)
        (by intro h; cases h)
        ((execInst_ret27_rel (msStub.toThreadSingle tsStub) rfl).mpr rfl)
    have hmsRetEq : msRet = msStub.setThread mainTid tsRet := by
      dsimp only [msRet, sRet]
      rw [applyThreadExec_ret27_setPC_eq msStub mainTid tsStub
        ((msStub.toThreadSingle tsStub).readReg64 (.gpr 27#5)) rfl]
      simp [tsRet, tsStub, tsPatch, ts₀, toyThread, MtState.toThreadSingle, CpuState.readReg64,
        RegFile.read, RegFile.write]
    have htsRet : msRet.threads mainTid = some tsRet := by
      rw [hmsRetEq]; simp [MtState.setThread]
    have hmemPres : MemPreservedOutside toyStackLo (ts₀.sp - 8#64) m₀ msRet.shared.mem := by
      intro a hout
      have hne1 : a ≠ toyOrigSp - 0x10#64 := by
        intro h; subst h; apply hout; exact ⟨by decide, by decide⟩
      have hne2 : a ≠ toyOrigSp - 0x18#64 := by
        intro h; subst h; apply hout; exact ⟨by decide, by decide⟩
      rw [hmsRetEq, MtState.setThread, hmsStubEq, MtState.setThread]
      simp [msPreempt₁, toyShared, mPreempt, Mem.write8, hne1, hne2]
    have hequiv : UserRegsEquiv ts₀ tsRet := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
      simp [tsRet, tsStub, tsPatch, RegFile.read, RegFile.write, hr]
    exact ⟨msPreempt₁, msStub, msRet, tsRet, .refl msPreempt₁, hstepStub,
      mtSteps_single hstepRet, htsRet, hequiv, hmemPres⟩
  obtain ⟨msP₂, tsP₂, hPsteps, hPts, _, _, hPP⟩ :=
    sigurg_handler_composition_lemma hP hP₀ (Or.inr hPreemptPath)
  exact ⟨⟨msB₂, tsB₂, hBsteps, hBts, hBP⟩, ⟨msP₂, tsP₂, hPsteps, hPts, hPP⟩⟩

/-! ## Section 4: `wpOneStep_tgkill_*` Iris Concurrency Unit Tests -/

/-- `wpOneStep_tgkill_einval` returns `-EINVAL` at `pc + 4` when `tgid ≤s 0` or `targetTid ≤s 0`. -/
private theorem test_wpOneStep_tgkill_einval
    {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {rb : MachineRegs}
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid0 : rb.x0.truncate 32 = 0#32) :
    iprop(ownMtFrag (atTid tid (fragCodeAt toyUserPc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E toyUserPc (fun opc =>
        iprop(⌜opc = some (toyUserPc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := -EINVAL })))) :=
  wpOneStep_tgkill_einval (by decide) hnr (by
    rw [htgid0]
    have h0 : (0#32 : BitVec 32).sle 0#32 = true := by decide
    simp [h0])

/-- `wpOneStep_tgkill_probe_self` returns `0#64` at `pc + 4` on `mainTid`. -/
private theorem test_wpOneStep_tgkill_probe_self
    {onExit : ProcessOutcome → Prop} {E : CoPset} {rb : MachineRegs}
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = BitVec.ofNat 32 mainTid)
    (htargetPos : (rb.x1.truncate 32).sle 0#32 = false)
    (htargetSelf : (rb.x1.truncate 32).toNat = mainTid)
    (hsig : rb.x2.truncate 32 = 0#32) :
    iprop(ownMtFrag (atTid mainTid (fragCodeAt toyUserPc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid mainTid (fragRegs rb))) ⊢
      wpOneStep onExit mainTid E toyUserPc (fun opc =>
        iprop(⌜opc = some (toyUserPc + 4#64)⌝ ∗
              ownMtFrag (atTid mainTid (fragRegs { rb with x0 := 0#64 })))) :=
  wpOneStep_tgkill_probe_self (by decide) rfl hnr htgid htargetPos htargetSelf hsig

/-- `wpOneStep_tgkill_sigurg_ignore_self` drops `SIGURG` under `SIG_IGN`, preserves
    `fragSigActions` and `fragSigMask`, frames `fragSigPending pend ∗ F`, and composes into `mtWp`. -/
private theorem test_wpOneStep_tgkill_sigurg_ignore_self_ign
    {onExit : ProcessOutcome → Prop} {E : CoPset} {rb : MachineRegs}
    {sm pend : BitVec 64} {F : MtIProp}
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = BitVec.ofNat 32 mainTid)
    (htargetPos : (rb.x1.truncate 32).sle 0#32 = false)
    (htargetSelf : (rb.x1.truncate 32).toNat = mainTid)
    (hsig : rb.x2.truncate 32 = LINUX_SIGURG)
    (hunmasked : (sm &&& sigMaskBit LINUX_SIGURG) = 0#64)
    (hcont :
      iprop((ownMtFrag (atTid mainTid (fragRegs { rb with x0 := 0#64 })) ∗
             ownMtFrag (atTid mainTid (fragSigActions (toySigUrgActions SIG_IGN))) ∗
             ownMtFrag (atTid mainTid (fragSigMask sm))) ∗
            (ownMtFrag (atTid mainTid (fragSigPending pend)) ∗ F)) ⊢
        mtWp onExit mainTid E (toyUserPc + 4#64)) :
    iprop((ownMtFrag (atTid mainTid (fragCodeAt toyUserPc (leBytes32 svc0Word))) ∗
           ownMtFrag (atTid mainTid (fragRegs rb)) ∗
           ownMtFrag (atTid mainTid (fragSigActions (toySigUrgActions SIG_IGN))) ∗
           ownMtFrag (atTid mainTid (fragSigMask sm))) ∗
          (ownMtFrag (atTid mainTid (fragSigPending pend)) ∗ F)) ⊢
      mtWp onExit mainTid E toyUserPc := by
  have hdisp : (toySigUrgActions SIG_IGN LINUX_SIGURG).handler = SIG_DFL ∨
      (toySigUrgActions SIG_IGN LINUX_SIGURG).handler = SIG_IGN :=
    Or.inr (by simp [toySigUrgActions])
  have hstep := wpOneStep_tgkill_sigurg_ignore_self (onExit := onExit) (tid := mainTid) (E := E)
    (pc := toyUserPc) (rb := rb) (sa := toySigUrgActions SIG_IGN) (sm := sm)
    (by decide) rfl hnr htgid htargetPos htargetSelf hsig hdisp hunmasked
  have hframed :=
    (Iris.BI.sep_mono hstep .rfl).trans
      (wpOneStep_frame_r (R := iprop(ownMtFrag (atTid mainTid (fragSigPending pend)) ∗ F)))
  refine hframed.trans ((wpOneStep_mono fun opc => ?_).trans wpOneStep_to_wp)
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine Iris.BI.pure_elim (opc = some (toyUserPc + 4#64)) Iris.BI.sep_elim_left fun hopc => ?_
  subst hopc
  exact Iris.BI.sep_elim_right.trans hcont

/-- `wpOneStep_tgkill_sigurg_ignore_self` also succeeds for `SIG_DFL`. -/
private theorem test_wpOneStep_tgkill_sigurg_ignore_self_dfl
    {onExit : ProcessOutcome → Prop} {E : CoPset} {rb : MachineRegs} {sm : BitVec 64}
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = BitVec.ofNat 32 mainTid)
    (htargetPos : (rb.x1.truncate 32).sle 0#32 = false)
    (htargetSelf : (rb.x1.truncate 32).toNat = mainTid)
    (hsig : rb.x2.truncate 32 = LINUX_SIGURG)
    (hunmasked : (sm &&& sigMaskBit LINUX_SIGURG) = 0#64) :
    iprop(ownMtFrag (atTid mainTid (fragCodeAt toyUserPc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid mainTid (fragRegs rb)) ∗
          ownMtFrag (atTid mainTid (fragSigActions (toySigUrgActions SIG_DFL))) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm))) ⊢
      wpOneStep onExit mainTid E toyUserPc (fun opc =>
        iprop(⌜opc = some (toyUserPc + 4#64)⌝ ∗
              ownMtFrag (atTid mainTid (fragRegs { rb with x0 := 0#64 })) ∗
              ownMtFrag (atTid mainTid (fragSigActions (toySigUrgActions SIG_DFL))) ∗
              ownMtFrag (atTid mainTid (fragSigMask sm)))) :=
  wpOneStep_tgkill_sigurg_ignore_self (by decide) rfl hnr htgid htargetPos htargetSelf hsig
    (Or.inl (by simp [toySigUrgActions])) hunmasked

/-! ## Section 5: Symbolic `SignalFrameRoundtrip` Tests (Arbitrary `CpuProfile` & POSIX `sig`) -/

/-- Symbolic exact `rt_sigreturn` round-trip over arbitrary `cpu : CpuProfile`, arbitrary
    POSIX `sig : BitVec 32`, and arbitrary `fromShared : Bool`, exercising both
    `exists_rtSigReturn_after_deliver_exact` and `rtSigReturn_after_deliver_exact`. -/
private theorem test_signalFrameRoundtrip_exact_symbolic
    {msRet : MtState} {tid : Tid} {ts ts_ret : ThreadState} {mem : Memory}
    {frameAddr : BitVec 64} {sig : BitVec 32} {sa : SigAction} {fromShared : Bool}
    {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr)
    (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (hxzr : ts.regs.read 31#5 = 0#64)
    (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack ts.sp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hdepth : ts_ret.sigTrampolineDepth = ts.sigTrampolineDepth + 1) :
    ∃ msFinal tsFinal,
      MtSigReturnStep msRet tid ts_ret msFinal true ∧
      msFinal.threads tid = some tsFinal ∧
      ExactUserRegs ts tsFinal ∧
      tsFinal.sigTrampolineDepth = ts.sigTrampolineDepth := by
  obtain ⟨msFinal, tsFinal, hret, _, htsF, _, hexact, hdepF⟩ :=
    exists_rtSigReturn_after_deliver_exact
      hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask hxzr htpidr hcan hoff hdepth
  obtain ⟨tsFinal', _, htsF', _, hexact', hdepF'⟩ :=
    rtSigReturn_after_deliver_exact hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask
      hxzr htpidr hcan hoff hdepth hret
  have htsEq : tsFinal' = tsFinal := Option.some.inj (htsF'.symm.trans htsF)
  subst htsEq
  exact ⟨msFinal, tsFinal', hret, htsF, hexact', hdepF'⟩

/-- Symbolic call-injection (`pushCall`) `rt_sigreturn` round-trip over arbitrary `cpu : CpuProfile`,
    arbitrary POSIX `sig : BitVec 32`, and arbitrary `fromShared : Bool`, exercising
    `patchUContextCall_memPreservedOutside`, `exists_rtSigReturn_after_deliver_pushCall`, and
    `rtSigReturn_after_deliver_pushCall`. -/
private theorem test_signalFrameRoundtrip_pushCall_symbolic
    {msRet : MtState} {tid : Tid} {ts ts_ret : ThreadState} {mem : Memory}
    {frameAddr newSp resumePc targetPc : BitVec 64} {sig : BitVec 32} {sa : SigAction}
    {fromShared : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr)
    (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hvaTot : frameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr
      (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid)
        frameAddr newSp resumePc targetPc)
      msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack newSp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hdepth : ts_ret.sigTrampolineDepth = ts.sigTrampolineDepth + 1) :
    MemPreservedOutside frameAddr (frameAddr + BitVec.ofNat 64 RT_SIGFRAME_TOTAL_BYTES)
      mem (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid)
        frameAddr newSp resumePc targetPc) ∧
    ∃ msFinal tsFinal,
      MtSigReturnStep msRet tid ts_ret msFinal true ∧
      msFinal.threads tid = some tsFinal ∧
      tsFinal.pc = targetPc ∧
      tsFinal.sp = newSp ∧
      tsFinal.regs.read 30#5 = resumePc ∧
      (∀ r : BitVec 5, r ≠ 30#5 → r ≠ 31#5 → tsFinal.regs.read r = ts.regs.read r) := by
  have hmem1 := writeRtSigFrame_memPreservedOutside mem frameAddr sig sa ts fromShared hvaTot siPid siUid
  have hmem2 := patchUContextCall_memPreservedOutside
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) frameAddr newSp resumePc targetPc hva
  have hmem2' : MemPreservedOutside frameAddr (frameAddr + BitVec.ofNat 64 RT_SIGFRAME_TOTAL_BYTES)
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid)
      (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid)
        frameAddr newSp resumePc targetPc) := by
    intro a hout
    apply hmem2 a
    rintro ⟨hlo, hhi⟩
    apply hout
    rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hlo ⊢
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hhi ⊢
    have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hregsOff : OFF_SF_MC_REGS.toNat = 0x138 := by decide
    have hpstOff : OFF_SF_MC_PSTATE.toNat = 0x240 := by decide
    have htotVal : RT_SIGFRAME_TOTAL_BYTES = 0x1260 := by decide
    have h1 : (frameAddr + OFF_SF_MC_REGS + 240#64).toNat = frameAddr.toNat + 0x228 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hregsOff]; simp only [BitVec.toNat_ofNat]; omega
    have h2 : (frameAddr + OFF_SF_MC_PSTATE).toNat = frameAddr.toNat + 0x240 := by
      rw [BitVec.toNat_add, hpstOff]; omega
    have h3 : (frameAddr + BitVec.ofNat 64 RT_SIGFRAME_TOTAL_BYTES).toNat = frameAddr.toNat + 0x1260 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, htotVal]; omega
    rw [h1] at hlo; rw [h2] at hhi; rw [h3]
    omega
  obtain ⟨msFinal, _, hret, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_rtSigReturn_after_deliver_pushCall
      hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask htpidr hcan hoff hdepth
  obtain ⟨tsFinal, _, htsF, _, hpcF, hspF, hlr, hregs, _, _, _, _, _, _, _, _, _, _⟩ :=
    rtSigReturn_after_deliver_pushCall hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask
      htpidr hcan hoff hdepth hret
  exact ⟨memPreservedOutside_trans hmem1 hmem2', msFinal, tsFinal, hret, htsF, hpcF, hspF, hlr, hregs⟩

/-! ## Section 6: `AsmCore.EnvModel.quiet` Exact Backward-Compatibility Tests -/

/-- `mtOpenStep_quiet_iff` collapses open-world `.quiet` stepping to internal `MtStepU`. -/
private theorem test_mtOpenStep_quiet_iff (prog : Arm64.Program)
    (ms ms' : MtState) (es es' : AsmCore.EnvModel.quiet.EnvState) :
    MtOpenStep prog AsmCore.EnvModel.quiet (ms, es) (ms', es') ↔
      (∃ ms₀', MtStepU prog ms ms₀' ∧ ms' = mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀')) ∧
      es' = es :=
  mtOpenStep_quiet_iff prog ms ms' es es'

/-- `processRunsToWithEnv_quiet_noOom_iff` and `processPartialRunsToWithEnv_quiet_iff` give exact
    equivalence between open-world `.quiet` and closed-world `ProcessRunsTo` / `ProcessPartialRunsTo`
    for multi-threaded programs (`prog.threading = .multiThread`). -/
private theorem test_processRunsToWithEnv_quiet_iff (prog : Arm64.Program)
    (hmt : prog.threading = .multiThread) (ms0 : MtState)
    (post : ProcessOutcome → Prop) (tracePost : ProcessOutcome → List Effect → Prop) :
    (ProcessRunsToWithEnv prog AsmCore.EnvModel.quiet ms0
        (fun out _ => post out) (fun _ _ => False) (fun out tr _ => tracePost out tr) ↔
      ProcessRunsTo prog ms0 post (fun _ => False) tracePost) ∧
    (ProcessPartialRunsToWithEnv prog AsmCore.EnvModel.quiet ms0
        (fun out _ => post out) (fun _ _ => False) (fun out tr _ => tracePost out tr) (fun _ _ _ => True) ↔
      ProcessPartialRunsTo prog ms0 post (fun _ => False) tracePost (fun _ _ => True)) :=
  ⟨processRunsToWithEnv_quiet_noOom_iff prog ms0 post tracePost hmt,
   processPartialRunsToWithEnv_quiet_iff prog ms0 post (fun _ => False) tracePost (fun _ _ => True)
     (ioTraceOblivious_const False) (fun _ => ioTraceOblivious_const True) hmt⟩

/-- Negative regression test (G1): open-world `*WithEnv` predicates reject single-threaded
    programs such as `Program.noSyscalls` (`Program.noSyscalls.threading = .singleThread`). -/
private theorem test_withEnv_rejects_singleThread (elfBytes : List (BitVec 8))
    (env : AsmCore.EnvModel) (ms0 : MtState)
    (pre : ProcessInputs → Prop)
    (postP : ProcessOutcome → List ExtEvent → Prop)
    (postE : ProcessInputs → ProcessOutcome → List ExtEvent → Prop)
    (oom : ProcessInputs → MtState → List ExtEvent → Prop) :
    (¬ ProcessRunsToWithEnv Program.noSyscalls env ms0 postP) ∧
    (¬ ProcessPartialRunsToWithEnv Program.noSyscalls env ms0 postP) ∧
    (¬ ElfRunsToWithEnv elfBytes env pre postE oom Program.noSyscalls) ∧
    (¬ ElfPartialRunsToWithEnv elfBytes env pre postE oom Program.noSyscalls) :=
  by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h.1

/-- Whole-binary `elfRunsToWithEnv_quiet_noOom_iff` and `elfPartialRunsToWithEnv_quiet_noOom_iff`
    hold universally over every valid CPU profile (`cpuPre := CpuProfile.Valid`). -/
private theorem test_elfRunsToWithEnv_quiet_iff (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop) (post : ProcessInputs → ProcessOutcome → Prop) :
    (ElfRunsToWithEnv elfBytes AsmCore.EnvModel.quiet pre
        (fun inputs out _ => post inputs out) (fun _ _ _ => False) Program.pureMem
        (fun _ _ _ _ => True) CpuProfile.Valid ↔
      ElfRunsTo elfBytes pre post (fun _ _ => False) Program.pureMem
        (fun _ _ _ => True) CpuProfile.Valid) ∧
    (ElfPartialRunsToWithEnv elfBytes AsmCore.EnvModel.quiet pre
        (fun inputs out _ => post inputs out) (fun _ _ _ => False) Program.pureMem
        (fun _ _ _ _ => True) (fun _ _ _ _ => True) CpuProfile.Valid ↔
      ElfPartialRunsTo elfBytes pre post (fun _ _ => False) Program.pureMem
        (fun _ _ _ => True) (fun _ _ _ => True) CpuProfile.Valid) :=
  ⟨elfRunsToWithEnv_quiet_noOom_iff elfBytes pre post Program.pureMem (fun _ _ _ => True) CpuProfile.Valid,
   elfPartialRunsToWithEnv_quiet_noOom_iff elfBytes pre post Program.pureMem (fun _ _ _ => True) CpuProfile.Valid⟩

/-! ## Section 7: Reactive `AsmCore.EnvModel`, POSIX `1..31` Signals, & `monoNs` Clock Tests -/

/-- `AsmCore.EnvModel.signalOnce` injects a process-directed POSIX signal (`LINUX_SIGTERM = 15`)
    into `sharedSigPending` via `MtOpenStep.external`, records `.extSignal` in `ioTrace`, and
    disallows further injections once `sent = true`. -/
private theorem test_envModel_signalOnce_sigterm (cpu : CpuProfile) :
    let ms := toyTwoThreadState (toyThread toyUserPc) (toyThread toyUserPc) toyHandlerPc toyMem cpu
    let ms' := { ms with
      shared := { ms.shared with
        sharedSigPending := ms.shared.sharedSigPending ||| sigMaskBit LINUX_SIGTERM
        ioTrace := ms.shared.ioTrace ++ [ExtEvent.extSignal LINUX_SIGTERM none] } }
    MtOpenStep Program.pureMem (AsmCore.EnvModel.signalOnce LINUX_SIGTERM none) (ms, false) (ms', true) ∧
    (ms'.shared.sharedSigPending &&& sigMaskBit LINUX_SIGTERM) ≠ 0#64 ∧
    (∀ ev sent', ¬ (AsmCore.EnvModel.signalOnce LINUX_SIGTERM none).canInject true ms'.shared.ioTrace ev sent') := by
  intro ms ms'
  have hrun : ms.procStatus = .Running := rfl
  have hcan : (AsmCore.EnvModel.signalOnce LINUX_SIGTERM none).canInject false ms.shared.ioTrace
      (.extSignal LINUX_SIGTERM none) true := ⟨rfl, rfl, rfl⟩
  have hstep : MtEnvStep (.extSignal LINUX_SIGTERM none) ms ms' :=
    (mtEnvStep_sendSig_sets_sharedSigPending).mpr ⟨rfl, by decide, rfl⟩
  have hopen : MtOpenStep Program.pureMem (AsmCore.EnvModel.signalOnce LINUX_SIGTERM none)
      (ms, false) (ms', true) :=
    MtOpenStep.external hrun hcan hstep
  have hbit : (ms'.shared.sharedSigPending &&& sigMaskBit LINUX_SIGTERM) ≠ 0#64 := by
    simp only [ms', ms, toyTwoThreadState, toyShared]
    decide
  exact ⟨hopen, hbit, fun ev sent' => envModel_signalOnce_done_not_canInject LINUX_SIGTERM none sent' _ ev⟩

/-- `AsmCore.EnvModel.signalOnce` injects a thread-directed POSIX signal (`LINUX_SIGURG = 23`)
    onto thread `2` via `MtOpenStep.external` and `mtEnvStep_sendThreadSig_sets_sigPending`. -/
private theorem test_envModel_signalOnce_thread_sigurg (cpu : CpuProfile) :
    let ts1 := toyThread toyUserPc
    let ts2 := toyThread toyUserPc
    let ms := toyTwoThreadState ts1 ts2 toyHandlerPc toyMem cpu
    let ms' := ({ ms with
      shared := { ms.shared with
        ioTrace := ms.shared.ioTrace ++ [ExtEvent.extSignal LINUX_SIGURG (some 2)] } }).setThread
      2 { ts2 with sigPending := ts2.sigPending ||| sigMaskBit LINUX_SIGURG }
    MtOpenStep Program.pureMem (AsmCore.EnvModel.signalOnce LINUX_SIGURG (some 2)) (ms, false) (ms', true) ∧
    ∃ ts2', ms'.threads 2 = some ts2' ∧ (ts2'.sigPending &&& sigMaskBit LINUX_SIGURG) ≠ 0#64 := by
  intro ts1 ts2 ms ms'
  have hrun : ms.procStatus = .Running := rfl
  have hcan : (AsmCore.EnvModel.signalOnce LINUX_SIGURG (some 2)).canInject false ms.shared.ioTrace
      (.extSignal LINUX_SIGURG (some 2)) true := ⟨rfl, rfl, rfl⟩
  have hts2 : ms.threads 2 = some ts2 := by simp [ms, toyTwoThreadState, mainTid]
  have hstep : MtEnvStep (.extSignal LINUX_SIGURG (some 2)) ms ms' :=
    (mtEnvStep_sendThreadSig_sets_sigPending).mpr ⟨rfl, by decide, ts2, hts2, rfl, rfl⟩
  have hopen : MtOpenStep Program.pureMem (AsmCore.EnvModel.signalOnce LINUX_SIGURG (some 2))
      (ms, false) (ms', true) :=
    MtOpenStep.external hrun hcan hstep
  refine ⟨hopen, { ts2 with sigPending := ts2.sigPending ||| sigMaskBit LINUX_SIGURG }, ?_, ?_⟩
  · simp [ms', MtState.setThread]
  · simp only [ts2, toyThread]; decide

/-- Causal `AsmCore.EnvModel.signalOnceAfter`: refuses injection before the `READY\n` banner is
    emitted on `stdout`, and enables `LINUX_SIGTERM` injection once `.outWrite .stdout` appears
    in `ioTrace`. -/
private theorem test_envModel_signalOnceAfter_causal :
    let ready : List (BitVec 8) := [0x52#8, 0x45#8, 0x41#8, 0x44#8, 0x59#8, 0x0a#8]
    let env := AsmCore.EnvModel.signalOnceAfter OutputStream.stdout ready LINUX_SIGTERM none
    (¬ env.canInject false [] (.extSignal LINUX_SIGTERM none) true) ∧
    (env.canInject false [.outWrite .stdout ready] (.extSignal LINUX_SIGTERM none) true) ∧
    (¬ env.canInject true [.outWrite .stdout ready] (.extSignal LINUX_SIGTERM none) true) := by
  intro ready env
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := ((envModel_signalOnceAfter_canInject_iff .stdout ready LINUX_SIGTERM none false true [] _).mp h).2.1
    have hfalse : ExtEvent.containsBytes (ExtEvent.ioTraceStreamBytes .stdout []) ready = false := by decide
    rw [hfalse] at hc; cases hc
  · exact (envModel_signalOnceAfter_canInject_iff .stdout ready LINUX_SIGTERM none false true
      [.outWrite .stdout ready] _).mpr ⟨rfl, by decide, rfl, rfl⟩
  · exact envModel_signalOnceAfter_done_not_canInject .stdout ready LINUX_SIGTERM none true _ _

/-- `AsmCore.EnvModel.signalSchedule` injects a finite schedule of POSIX signals (`SIGTERM`, then
    `SIGUSR1`) in order and becomes closed-world once exhausted (`rem = []`). -/
private theorem test_envModel_signalSchedule (cpu : CpuProfile) :
    let sched : List (BitVec 32 × Option Nat) := [(LINUX_SIGTERM, none), (LINUX_SIGUSR1, some mainTid)]
    let env := AsmCore.EnvModel.signalSchedule sched
    let ms0 := toyTwoThreadState (toyThread toyUserPc) (toyThread toyUserPc) toyHandlerPc toyMem cpu
    let ms1 := { ms0 with
      shared := { ms0.shared with
        sharedSigPending := ms0.shared.sharedSigPending ||| sigMaskBit LINUX_SIGTERM
        ioTrace := ms0.shared.ioTrace ++ [ExtEvent.extSignal LINUX_SIGTERM none] } }
    let ts1 := toyThread toyUserPc
    let ms2 := ({ ms1 with
      shared := { ms1.shared with
        ioTrace := ms1.shared.ioTrace ++ [ExtEvent.extSignal LINUX_SIGUSR1 (some mainTid)] } }).setThread
      mainTid { ts1 with sigPending := ts1.sigPending ||| sigMaskBit LINUX_SIGUSR1 }
    MtOpenSteps Program.pureMem env (ms0, sched) (ms2, []) ∧
    (∀ ev rem', ¬ env.canInject [] ms2.shared.ioTrace ev rem') := by
  intro sched env ms0 ms1 ts1 ms2
  have h1 : MtOpenStep Program.pureMem env (ms0, sched) (ms1, [(LINUX_SIGUSR1, some mainTid)]) :=
    MtOpenStep.external rfl
      ((envModel_signalSchedule_cons_canInject_iff sched LINUX_SIGTERM none _ _ _ _).mpr ⟨rfl, rfl⟩)
      ((mtEnvStep_sendSig_sets_sharedSigPending).mpr ⟨rfl, by decide, rfl⟩)
  have hts1 : ms1.threads mainTid = some ts1 := by simp [ms1, ms0, toyTwoThreadState, ts1]
  have h2 : MtOpenStep Program.pureMem env (ms1, [(LINUX_SIGUSR1, some mainTid)]) (ms2, []) :=
    MtOpenStep.external rfl
      ((envModel_signalSchedule_cons_canInject_iff sched LINUX_SIGUSR1 (some mainTid) [] [] _ _).mpr ⟨rfl, rfl⟩)
      ((mtEnvStep_sendThreadSig_sets_sigPending).mpr ⟨rfl, by decide, ts1, hts1, rfl, rfl⟩)
  exact ⟨MtOpenSteps.step h1 (MtOpenSteps.step h2 (MtOpenSteps.refl _)),
    fun ev rem' => envModel_signalSchedule_nil_not_canInject sched rem' _ ev⟩

/-- `AsmCore.EnvModel.arbitraryTime` advances `monoNs` monotonically (`none → some 1_000_000_000 →
    some 2_500_000_000`) via `MtOpenStep.external` / `ExtEvent.extTick`, and `MtClockGettimeStep`
    writes the corresponding `Timespec.ofNs` into user memory. -/
private theorem test_envModel_arbitraryTime_and_clock_gettime (cpu : CpuProfile) :
    let ms0 := toyTwoThreadState (toyThread toyUserPc) (toyThread toyUserPc) toyHandlerPc toyMem cpu
    let ms1 := { ms0 with
      shared := { ms0.shared with
        monoNs := some (ms0.shared.monoNs.getD 0 + 1000000000)
        ioTrace := ms0.shared.ioTrace ++ [ExtEvent.extTick 1000000000] } }
    let ms2 := { ms1 with
      shared := { ms1.shared with
        monoNs := some (ms1.shared.monoNs.getD 0 + 1500000000)
        ioTrace := ms1.shared.ioTrace ++ [ExtEvent.extTick 1500000000] } }
    MtOpenSteps Program.pureMem AsmCore.EnvModel.arbitraryTime (ms0, ()) (ms2, ()) ∧
    ms2.shared.monoNs = some 2500000000 ∧
    ms0.shared.monoNs.getD 0 ≤ ms2.shared.monoNs.getD 0 ∧
    Timespec.ofNs 2500000000 = { sec := 2#64, nsec := ⟨500000000, by simp [NSEC_PER_SEC]⟩ } ∧
    (let tsClk := { toyThread toyUserPc with regs := toyRegs.write 1#5 (toyOrigSp - 0x20#64) }
     ∃ msClk', MtClockGettimeStep ms2 mainTid tsClk 2500000000 msClk' ∧
       msClk'.shared.mem.readBytes (toyOrigSp - 0x20#64) TIMESPEC_SIZE =
         encodeTimespec (Timespec.ofNs 2500000000)) := by
  intro ms0 ms1 ms2
  have ht1 : MtEnvStep (.extTick 1000000000) ms0 ms1 :=
    (mtEnvStep_extTick_advances_monoNs).mpr ⟨rfl, rfl⟩
  have ht2 : MtEnvStep (.extTick 1500000000) ms1 ms2 :=
    (mtEnvStep_extTick_advances_monoNs).mpr ⟨rfl, rfl⟩
  have ho1 : MtOpenStep Program.pureMem AsmCore.EnvModel.arbitraryTime (ms0, ()) (ms1, ()) :=
    MtOpenStep.external rfl ⟨1000000000, rfl⟩ ht1
  have ho2 : MtOpenStep Program.pureMem AsmCore.EnvModel.arbitraryTime (ms1, ()) (ms2, ()) :=
    MtOpenStep.external rfl ⟨1500000000, rfl⟩ ht2
  have hle : ms0.shared.monoNs.getD 0 ≤ ms2.shared.monoNs.getD 0 :=
    Nat.le_trans (mtEnvStep_extTick_monoNs_le ht1) (mtEnvStep_extTick_monoNs_le ht2)
  have hmono : ms2.shared.monoNs = some 2500000000 := by
    simp only [ms2, ms1, ms0, toyTwoThreadState, toyShared, Option.getD]
  have hts_eq : Timespec.ofNs 2500000000 = { sec := 2#64, nsec := ⟨500000000, by simp [NSEC_PER_SEC]⟩ } := by
    simp only [Timespec.ofNs, NSEC_PER_SEC]
  refine ⟨MtOpenSteps.step ho1 (MtOpenSteps.step ho2 (MtOpenSteps.refl _)), hmono, hle, hts_eq, ?_⟩
  intro tsClk
  have htp : tsClk.regs.read 1#5 = toyOrigSp - 0x20#64 := by decide
  have hcw : ms2.shared.mem.canWrite (toyOrigSp - 0x20#64) TIMESPEC_SIZE = true := by
    simp only [ms2, ms1, ms0, toyTwoThreadState, toyShared, toyMem, toyCodeMem,
      Mem.canWrite, Mem.allPerm, Mem.perm, Mem.ofFn]
    decide
  let mem' := ms2.shared.mem.writeBytes (toyOrigSp - 0x20#64) (encodeTimespec (Timespec.ofNs 2500000000))
  let ts' : ThreadState :=
    { tsClk with regs := tsClk.regs.write 0#5 0#64, pc := tsClk.pc + 4#64, exclMon := none }
  let threads1 := MtState.invalidateOtherMonitors ms2.threads mainTid ms2.shared.mem mem'
  let msClk' : MtState :=
    { ms2 with shared := { ms2.shared with mem := mem' }, threads := threads1 }.setThread mainTid ts'
  refine ⟨msClk', ?_, ?_⟩
  · unfold MtClockGettimeStep
    simp only [htp, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨tsClk.sve, rfl, rfl, rfl⟩
  · have hrb : ∀ (bs : List (BitVec 8)) (m : Memory) (a : BitVec 64),
        bs.length < 2 ^ 64 → (m.writeBytes a bs).readBytes a bs.length = bs := by
      intro bs
      induction bs with
      | nil => intro m a _; rfl
      | cons b rest ih =>
        intro m a hlen
        simp only [List.length_cons] at hlen
        simp only [List.length_cons, Mem.writeBytes, Mem.readBytes, List.cons.injEq]
        refine ⟨?_, ih (m.write8 a b) (a + 1#64) (by omega)⟩
        have hkeep : ∀ (l : List (BitVec 8)) (m0 : Memory) (base : BitVec 64),
            (∀ i : Nat, i < l.length → base + BitVec.ofNat 64 i ≠ a) →
            (m0.writeBytes base l).read8 a = m0.read8 a := by
          intro l
          induction l with
          | nil => intro m0 base _; rfl
          | cons c cs ihc =>
            intro m0 base hne
            simp only [Mem.writeBytes]
            rw [ihc (m0.write8 base c) (base + 1#64) (fun i hi => by
              have heq : (base + 1#64) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by bv_omega
              rw [heq]; exact hne (i + 1) (Nat.succ_lt_succ hi))]
            have h0 : base ≠ a := by simpa using hne 0 (Nat.zero_lt_succ _)
            simp [Mem.read8, Mem.write8, h0.symm]
        rw [hkeep rest (m.write8 a b) (a + 1#64) (fun i hi heq => by
          have hsub : BitVec.ofNat 64 (i + 1) = 0#64 := by bv_omega
          have := congrArg BitVec.toNat hsub
          simp only [BitVec.toNat_ofNat] at this
          omega)]
        simp [Mem.read8, Mem.write8]
    have hlen : (encodeTimespec (Timespec.ofNs 2500000000)).length = TIMESPEC_SIZE := by
      simp [encodeTimespec, leBytes64, TIMESPEC_SIZE]
    change (ms2.shared.mem.writeBytes (toyOrigSp - 0x20#64)
      (encodeTimespec (Timespec.ofNs 2500000000))).readBytes (toyOrigSp - 0x20#64) TIMESPEC_SIZE =
      encodeTimespec (Timespec.ofNs 2500000000)
    rw [← hlen]
    exact hrb _ _ _ (by rw [hlen]; decide)

end ProofLib.Arm64.Testing.Concurrency.SignalPreemptTests
