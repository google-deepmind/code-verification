/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Core.World
public import ProofLib.X86.Core.Model
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.SyscallFsDefsCore
public import ProofLib.Core.ModelFileSyscallsCore
public import ProofLib.Core.ModelVmSyscallsCore
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelBasicSyscallsCore
import ProofLib.Core.ModelVmProtectCore
import ProofLib.Core.ModelVmRemapCore
import ProofLib.Core.ModelVmMadviseCore
import ProofLib.Core.ModelSignalSyscallsCore
import ProofLib.Core.ModelOracleSyscallsCore
import ProofLib.Core.ModelSyscallsPpollCore

/-!
# Minimal Raw Linux x86-64 Syscall Step Rules (`ProofLib.X86.Core.ModelSyscalls`)

- **Layer / Role**: Internal engine syscall transition rules (`ProofLib.X86:Proof`, imported
  privately by `ProofLib.X86.Logic.Core`).
- **Purpose**:
  1. Defines `syscallBytes` (`0F 05`), `afterSyscallRegs` (kernel-clobbered `rcx`/`r11`,
     `rax := ret`), `ownFragAfterSyscall`, `syscallPreState`, `x86ArgsOfRegs`, and
     `SyscallStepObligation`.
  2. Proves `wrapSvcState` / `evalSvcRel` preservation (preserving frozen memory) and
     lifts `AtomSep.LinuxSyscallStep` over `x86SyscallEnv` into `SyscallStepObligation`.
  3. Provides general 6-argument `SYSCALL` stepping (`step_syscall_custom_raw`,
     `step_syscall_regs_only`), minimal `exit` / `exit_group` / `write` rules, and pure memory
     `write32` / `write64` / `write128` / `writeBytes` bridges.
-/

public section

local stepindex Nat

set_option autoImplicit false

namespace X86.Model

open Iris
open X86 X86.Process X86.World

local infixr:65 " ⊙ " => ORA.op

/-! ## 1. `SYSCALL` Encoding, Register Conventions, & Obligation -/

/-- Two-byte x86-64 `SYSCALL` opcode (`0x0F 0x05`). -/
@[expose] def syscallBytes : List (BitVec 8) := [0x0F#8, 0x05#8]

/-- Architectural register bank after a normal returning x86-64 `SYSCALL` (`SYSRETQ`) with
    kernel-clobbered `rcx := rcx'` and `r11 := r11'`, and return value `rax := ret`. -/
@[expose] def afterSyscallRegs (rb : X86Regs) (rcx' r11' ret : BitVec 64) : X86Regs :=
  { rb with
    regs := ((rb.regs.set .rcx rcx').set .r11 r11').set .rax ret }

/-- Register ownership after a normal returning x86-64 `SYSCALL`, existentially quantifying over
    the Linux-clobbered `rcx` and `r11` values while setting `rax := ret`. -/
abbrev ownFragAfterSyscall (rb : X86Regs) (ret : BitVec 64) : UPred X86WorldUR :=
  iprop(∃ rcx' : BitVec 64, ∃ r11' : BitVec 64,
    ownFrag (fragRegs (afterSyscallRegs rb rcx' r11' ret)))

/-- State prepared by `execInstWithSvc` before calling the syscall handler on `SYSCALL`. -/
@[expose] def syscallPreState (s : X86.State) : X86.State :=
  (s.writeReg64 .rcx (s.rip + 2#64)).writeReg64 .r11 s.rflags.toBitVec64

/-- Linux x86-64 `SYSCALL` arguments extracted purely from an architectural register bank `rb`. -/
@[expose] def x86ArgsOfRegs (rb : X86Regs) : AsmCore.SyscallArgs :=
  { a0 := rb.regs.get .rdi
    a1 := rb.regs.get .rsi
    a2 := rb.regs.get .rdx
    a3 := rb.regs.get .r10
    a4 := rb.regs.get .r8
    a5 := rb.regs.get .r9
    sp := rb.regs.get .rsp }

/-- Raw single-step relational transition obligation for `SYSCALL` (`0F 05`) under
    `X86.Program.pureMem` over `X86WorldUR`. -/
@[expose] def SyscallStepObligation
    (onExit : AsmCore.Process.ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop) (pc : BitVec 64) (rb : X86Regs) (fExtra : X86MachineFrag)
    (post : BitVec 64 → UPred X86WorldUR) : Prop :=
  ∀ s : X86.State,
    s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
    X86WorldRel s (fragCodeAt pc syscallBytes ⊙ (fragRegs rb ⊙ fExtra)) →
    (∃ sNext, evalSvcRel X86.Syscall.standard (syscallPreState s) sNext) ∧
    ∀ sNext, evalSvcRel X86.Syscall.standard (syscallPreState s) sNext →
      (∃ out, SingleTerminatedOutcome sNext out ∧ onExit out) ∨
      (sNext.status = .OutOfMemory ∧ oom sNext) ∨
      (∃ msg, sNext.status = .Exception msg ∧ onFault msg) ∨
      (sNext.status = .Running ∧
        ∃ fPost : X86MachineFrag,
          (∀ frame, X86WorldRel s ((fragCodeAt pc syscallBytes ⊙ (fragRegs rb ⊙ fExtra)) ⊙ frame) →
            X86WorldRel sNext (fPost ⊙ frame)) ∧
          (ownFrag fPost ⊢ post sNext.rip))

theorem decode_syscallBytes : X86.decode syscallBytes = some (.syscall, 2) := by
  decide

theorem x86Args_syscallPreState (s : X86.State) :
    x86Args (syscallPreState s) = x86Args s := by
  unfold x86Args syscallPreState
  simp only [CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

theorem rax_syscallPreState (s : X86.State) :
    (syscallPreState s).readReg64 .rax = s.readReg64 .rax := rfl

theorem x86Args_of_regs_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb) :
    x86Args s = x86ArgsOfRegs rb := by
  subst hrb; rfl

theorem evalSvc_mem_eq_of_keeps_frozen {svc : X86.State → X86.State} {s : X86.State}
    (h : ∀ a, (s.mem.perm a).frozen = true → (svc s).mem.cells a = s.mem.cells a) :
    (evalSvc svc s).mem = (svc s).mem := by
  dsimp only [evalSvc, wrapSvcState]
  cases hm : (svc s).mem with
  | mk cells =>
    congr 1
    funext a
    cases hc : s.mem.cells a with
    | none => rfl
    | some entry =>
      rcases entry with ⟨optMeta, b⟩
      cases optMeta with
      | none => rfl
      | some pm =>
        rcases pm with ⟨p, v⟩
        by_cases hf : p.frozen = true
        · simp only [hf, ↓reduceIte]
          have hpf : (s.mem.perm a).frozen = true := by
            simp only [AsmCore.Mem.perm, hc, Option.frozen, hf]
          have ha := h a hpf
          rw [hm, hc] at ha
          exact ha.symm
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem wrapSvcState_eq_of_keeps_frozen {s sRaw : X86.State}
    (hm : ∀ a, (s.mem.perm a).frozen = true → sRaw.mem.cells a = s.mem.cells a) :
    wrapSvcState s sRaw = sRaw := by
  have hmem : (wrapSvcState s sRaw).mem = sRaw.mem :=
    evalSvc_mem_eq_of_keeps_frozen (svc := fun _ => sRaw) hm
  apply CpuState.ext
  all_goals first | rfl | exact hmem

theorem evalSvcRel_iff_of_det {svc : SvcRel AsmCore.LinuxOsState AsmCore.LinuxVmMeta}
    {s sRaw sNext : X86.State}
    (hdet : ∀ t, svc s t ↔ t = sRaw)
    (hm : ∀ a, (s.mem.perm a).frozen = true → sRaw.mem.cells a = s.mem.cells a) :
    evalSvcRel svc s sNext ↔
      ∃ rcx' r11' : BitVec 64, sNext = (sRaw.writeReg64 .rcx rcx').writeReg64 .r11 r11' := by
  have hwrap := wrapSvcState_eq_of_keeps_frozen hm
  constructor
  · rintro ⟨t, rcx', r11', ht, rfl⟩
    rw [(hdet t).mp ht, hwrap]
    exact ⟨rcx', r11', rfl⟩
  · rintro ⟨rcx', r11', rfl⟩
    exact ⟨sRaw, rcx', r11', (hdet sRaw).mpr rfl, by rw [hwrap]⟩

private theorem ownFragAfterSyscall_intro (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    ownFrag (fragRegs (afterSyscallRegs rb rcx' r11' ret)) ⊢ ownFragAfterSyscall rb ret :=
  (BI.exists_intro (Ψ := fun r11' => ownFrag (fragRegs (afterSyscallRegs rb rcx' r11' ret))) r11').trans
    (BI.exists_intro (Ψ := fun rcx' => iprop(∃ r11' : BitVec 64,
      ownFrag (fragRegs (afterSyscallRegs rb rcx' r11' ret)))) rcx')

private theorem applySyscallResult_fields (s : X86.State) (r : AsmCore.SyscallResult) :
    (applySyscallResult s r).mem = r.mem ∧
    (applySyscallResult s r).os = r.os ∧
    (applySyscallResult s r).status = r.status ∧
    (applySyscallResult s r).fsBase = s.fsBase ∧
    (applySyscallResult s r).gsBase = s.gsBase ∧
    (applySyscallResult s r).cpu = s.cpu ∧
    (applySyscallResult s r).mxcsr = s.mxcsr := by
  unfold applySyscallResult
  cases r.writeRet <;> cases r.advancePc <;>
    simp [CpuState.writeReg64, CpuState.setRip]

private theorem applySyscallResult_running_regs {s : X86.State} {pc : BitVec 64} {rb : X86Regs}
    {r : AsmCore.SyscallResult} (rcx' r11' : BitVec 64)
    (hrip : s.rip = pc) (hrb : X86Regs.ofState s = rb)
    (hwr : r.writeRet = true) (hadv : r.advancePc = true) :
    (((applySyscallResult (syscallPreState s) r).writeReg64 .rcx rcx').writeReg64 .r11 r11').rip =
      pc + 2#64 ∧
    X86Regs.ofState (((applySyscallResult (syscallPreState s) r).writeReg64 .rcx rcx').writeReg64
      .r11 r11') = afterSyscallRegs rb rcx' r11' r.ret := by
  unfold applySyscallResult syscallPreState afterSyscallRegs
  simp only [hwr, hadv, ↓reduceIte, hrip, CpuState.writeReg64, CpuState.readReg64, CpuState.setRip,
    RegFile.get, RegFile.set]
  refine ⟨trivial, ?_⟩
  cases hrb; rfl

theorem syscall_standard_read {s s' : X86.State} (h : s.readReg64 .rax = __NR_read) : X86.Syscall.standard s s' ↔ X86.execReadRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_write {s s' : X86.State} (h : s.readReg64 .rax = __NR_write) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execWrite s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_writev {s s' : X86.State} (h : s.readReg64 .rax = __NR_writev) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execWritev s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_brk {s s' : X86.State} (h : s.readReg64 .rax = __NR_brk) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execBrk s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_getpid {s s' : X86.State} (h : s.readReg64 .rax = __NR_getpid) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execGetpid s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_exit {s s' : X86.State} (h : s.readReg64 .rax = __NR_exit) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execExit s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_arch_prctl {s s' : X86.State} (h : s.readReg64 .rax = __NR_arch_prctl) : X86.Syscall.standard s s' ↔ s' = X86.execArchPrctl s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_gettid {s s' : X86.State} (h : s.readReg64 .rax = __NR_gettid) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execGetpid s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_futex {s s' : X86.State} (h : s.readReg64 .rax = __NR_futex) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execFutex s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_set_tid_address {s s' : X86.State} (h : s.readReg64 .rax = __NR_set_tid_address) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execSetTidAddress s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_exit_group {s s' : X86.State} (h : s.readReg64 .rax = __NR_exit_group) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execExit s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl

/-! ## 2. General `SYSCALL` Step Rules & `LinuxSyscallStep` Bridge -/

/-- General single-step `SYSCALL` (`0F 05`) rule for any hook-free `prog` whose `prog.svc`
    deterministically returns `ret` in `rax` (leaving `mem`, `fsBase`, `gsBase`, `os`
    unchanged) and nondeterministically havocs `rcx` and `r11`. -/
theorem step_syscall_regs_only_prog {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {ret : BitVec 64}
    (hext : prog.externAt? pc = none)
    (hsvc : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      ∀ sRaw : X86.State, prog.svc (syscallPreState s) sRaw ↔
        sRaw = applySyscallResult (syscallPreState s) (AsmCore.SyscallResult.retVal s.mem s.os ret)) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc syscallBytes) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗ ownFragAfterSyscall rb ret)) := by
  refine step_svc_raw_general hext (by decide) (by decide) decode_syscallBytes
    fun s hrun hrip hrel => ?_
  have hrb : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  let r := AsmCore.SyscallResult.retVal s.mem s.os ret
  let sDet := applySyscallResult (syscallPreState s) r
  have hdet := hsvc s hrun hrip hrb
  obtain ⟨hmem, hos, hstat, hfs, hgs, hcpu, hmx⟩ := applySyscallResult_fields (syscallPreState s) r
  have hsIff : ∀ sNext, evalSvcRel prog.svc (syscallPreState s) sNext ↔
      ∃ rcx' r11' : BitVec 64, sNext = (sDet.writeReg64 .rcx rcx').writeReg64 .r11 r11' :=
    fun sNext => evalSvcRel_iff_of_det hdet (fun _ _ => by rw [hmem]; rfl)
  refine ⟨⟨(sDet.writeReg64 .rcx 0#64).writeReg64 .r11 0#64, (hsIff _).mpr ⟨0#64, 0#64, rfl⟩⟩,
    fun sNext hsNext => ?_⟩
  rcases (hsIff sNext).mp hsNext with ⟨rcx', r11', rfl⟩
  obtain ⟨hrip', hregs'⟩ := applySyscallResult_running_regs (r := r) rcx' r11' hrip hrb rfl rfl
  refine Or.inr (Or.inr (Or.inr ⟨hstat, fragRegs (afterSyscallRegs rb rcx' r11' ret), ?_, ?_⟩))
  · intro frame hfr
    have hupd := x86WorldRel_update_regs_only (s := s)
      (s' := (sDet.writeReg64 .rcx rcx').writeReg64 .r11 r11') hmem hfs hgs hos rfl hfr hcpu
      (by change sDet.mxcsr &&& _ = _; rw [hmx]; rfl)
    rw [hregs'] at hupd; exact hupd
  · rw [hrip']
    exact pure_sep_intro_l rfl (ownFragAfterSyscall_intro rb rcx' r11' ret)

/-- Central bridge lifting any architecture-neutral `AtomSep.LinuxSyscallStep` over `x86SyscallEnv`
    into a raw x86-64 `SyscallStepObligation`. -/
theorem syscallStepObligation_of_linuxSyscallStep
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {nr : BitVec 64}
    {h : AsmCore.SyscallHandlerRel}
    {fPre : AtomSep.LinuxMemFrag}
    {postCore : BitVec 64 → AtomSep.LinuxMemFrag → Prop}
    {post : BitVec 64 → UPred X86WorldUR}
    (hnr : rb.regs.get .rax = nr)
    (hdisp : ∀ s s' : X86.State, s.readReg64 .rax = nr →
      (X86.Syscall.standard s s' ↔ liftRel h s s'))
    (hstep : AtomSep.LinuxSyscallStep x86SyscallEnv h (x86ArgsOfRegs rb) fPre
      onExit (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      iprop(ownFragAfterSyscall rb ret ∗ ownFrag (ofLinux fPost)) ⊢
        post (pc + 2#64)) :
    SyscallStepObligation onExit oom onFault pc rb (ofLinux fPre) post := by
  intro s _ hrip hrb hrel
  have hlinPre : AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os fPre := by
    have hlinAll := hrel.2.2.2.2.2.2.2
    simp only [X86MachineFrag.op_linux, fragCodeAt, fragRegs, ofLinux,
      AtomSep.LinuxMemFrag.empty_op] at hlinAll
    exact AtomSep.linuxMemRel_mono_right hlinAll
  obtain ⟨⟨r0, hr0⟩, hsafe⟩ := hstep s.mem s.os hrel.1 hrel.2.1 hlinPre
  have hrax : (syscallPreState s).readReg64 .rax = nr := by
    rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = nr; rw [hrb]; exact hnr
  have hargs : x86Args (syscallPreState s) = x86ArgsOfRegs rb := by
    rw [x86Args_syscallPreState, x86Args_of_regs_eq hrb]
  constructor
  · let sRaw := applySyscallResult (syscallPreState s) r0
    refine ⟨((wrapSvcState (syscallPreState s) sRaw).writeReg64 .rcx 0#64).writeReg64 .r11 0#64,
      sRaw, 0#64, 0#64, ?_, rfl⟩
    rw [hdisp (syscallPreState s) sRaw hrax]
    unfold liftRel; rw [hargs]
    exact hr0 (fun r => sRaw = applySyscallResult (syscallPreState s) r) rfl
  · rintro sNext ⟨sRaw, rcx', r11', hstd, rfl⟩
    rw [hdisp (syscallPreState s) sRaw hrax] at hstd
    unfold liftRel at hstd; rw [hargs] at hstd
    obtain ⟨r, rfl, hfr, hout⟩ :=
      hsafe (fun r => sRaw = applySyscallResult (syscallPreState s) r) hstd
    obtain ⟨hmem, hos, hstat, hfs, hgs, hcpu, hmx⟩ := applySyscallResult_fields (syscallPreState s) r
    have hwrap : wrapSvcState (syscallPreState s) (applySyscallResult (syscallPreState s) r) =
        applySyscallResult (syscallPreState s) r :=
      wrapSvcState_eq_of_keeps_frozen (fun a hf => by rw [hmem]; exact hfr a hf)
    rw [hwrap]
    rcases hout with ⟨out, hterm, hexit⟩ | ⟨_, hoom⟩ | ⟨hrun', hwr, hadv, hva', hsig', fPost, hupd, hp⟩
    · refine Or.inl ⟨out, ?_, hexit⟩
      rcases hterm with ⟨code, hst, houtEq⟩ | ⟨sig, hst, houtEq⟩
      · exact Or.inl ⟨code, by change (applySyscallResult (syscallPreState s) r).status = _; rw [hstat, hst],
          by change out = AsmCore.Process.ProcessOutcome.ofOsState code (applySyscallResult (syscallPreState s) r).os
             rw [hos]; exact houtEq⟩
      · exact Or.inr ⟨sig, by change (applySyscallResult (syscallPreState s) r).status = _; rw [hstat, hst],
          by change out = AsmCore.Process.ProcessOutcome.ofOsSignal sig (applySyscallResult (syscallPreState s) r).os
             rw [hos]; exact houtEq⟩
    · exact False.elim hoom
    · obtain ⟨hrip', hregs'⟩ := applySyscallResult_running_regs rcx' r11' hrip hrb hwr hadv
      refine Or.inr (Or.inr (Or.inr ⟨by change (applySyscallResult (syscallPreState s) r).status = _; rw [hstat, hrun'],
        fragRegs (afterSyscallRegs rb rcx' r11' r.ret) ⊙ ofLinux fPost, ?_, ?_⟩))
      · exact x86WorldRel_upd_linux_code (rb := rb)
          (fun frame hfrIn => by
            change AtomSep.LinuxMemRel _ (applySyscallResult (syscallPreState s) r).mem
              (applySyscallResult (syscallPreState s) r).os _
            rw [hmem, hos]; exact hupd frame hfrIn)
          hregs' hfs hgs
          (by change X86UserVaMapped (applySyscallResult (syscallPreState s) r).mem
              rw [hmem]; exact hva')
          (by change AtomSep.SigStateInvCore (applySyscallResult (syscallPreState s) r).os
              rw [hos]; exact hsig')
          hcpu
          (by change (applySyscallResult (syscallPreState s) r).mxcsr &&& _ = _; rw [hmx]; rfl)
      · rw [hrip', ownFrag_op]
        exact (BI.sep_mono_left (ownFragAfterSyscall_intro rb rcx' r11' r.ret)).trans
          (hpost r.ret fPost hp)

theorem syscallStepObligation_of_linuxSyscallStep_eq
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {nr ret : BitVec 64}
    {h : AsmCore.SyscallHandlerRel}
    {fPre fPost : AtomSep.LinuxMemFrag}
    (hnr : rb.regs.get .rax = nr)
    (hdisp : ∀ s s' : X86.State, s.readReg64 .rax = nr →
      (X86.Syscall.standard s s' ↔ liftRel h s s'))
    (hstep : AtomSep.LinuxSyscallStep x86SyscallEnv h (x86ArgsOfRegs rb) fPre
      onExit (fun _ _ => False) (fun r f => r = ret ∧ f = fPost)) :
    SyscallStepObligation onExit oom onFault pc rb (ofLinux fPre)
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb ret ∗ ownFrag (ofLinux fPost)))) :=
  syscallStepObligation_of_linuxSyscallStep hnr hdisp hstep fun _ _ ⟨hret, hf⟩ => by
    subst hret; subst hf; exact pure_sep_intro_l rfl .rfl

/-- Lift a `LinuxSyscallStep` proved for deterministic `AsmCore.execRead` into `AsmCore.execReadRel`
    whenever `fPre` rules out a `.devUrandom` descriptor on `args.a0`. -/
theorem linuxSyscallStep_execReadRel_of_execRead {env : AtomSep.LinuxSyscallEnv}
    {args : AsmCore.SyscallArgs} {fPre : AtomSep.LinuxMemFrag}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {onOom : AsmCore.Memory → AsmCore.LinuxOsState → Prop}
    {post : BitVec 64 → AtomSep.LinuxMemFrag → Prop}
    (hnot : ∀ m os, AtomSep.LinuxMemRel env.cfg m os fPre →
      match os.fs.lookupFd (args.a0.truncate 32) with
      | .ok (_, desc) => (desc.kind == .devUrandom) = false
      | _ => True)
    (hs : AtomSep.LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead)
            args fPre onExit onOom post) :
    AtomSep.LinuxSyscallStep env AsmCore.execReadRel args fPre onExit onOom post := by
  intro m os hva hsig hrel
  have hEq : AsmCore.execReadRel env.abi args m os =
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead env.abi args m os := by
    funext P
    unfold AsmCore.execReadRel AsmCore.SyscallHandlerRel.ofFn
    have hn := hnot m os hrel
    cases hlu : os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, desc⟩
      rw [hlu] at hn; simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rw [hEq]
  exact hs m os hva hsig hrel

private theorem fs_lookupFd_eq_ok_of_fds {fs : AsmCore.FsState} {rawFd : BitVec 32} {desc : AsmCore.FdEntry}
    (hslt : rawFd.slt 0#32 = false) (hfds : fs.fds (rawFd.zeroExtend 64) = some desc) :
    fs.lookupFd rawFd = .ok (rawFd.zeroExtend 64, desc) := by
  obtain ⟨slot, ofd, hlook, _, _, hdesc⟩ := AtomSep.fs_lookupFdSlot_eq_ok_of_fds hslt hfds
  unfold AsmCore.FsState.lookupFd
  rw [hlook, ← hdesc]

/-- Specialized `linuxSyscallStep_execReadRel_of_execRead` for `fd = 0` (`stdin`) with a
    `fragStdin` fragment on the right of a product. -/
theorem linuxSyscallStep_execReadRel_of_stdin_right {env : AtomSep.LinuxSyscallEnv}
    {args : AsmCore.SyscallArgs} {fBuf : AtomSep.LinuxMemFrag} {rem : List (BitVec 8)}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {onOom : AsmCore.Memory → AsmCore.LinuxOsState → Prop}
    {post : BitVec 64 → AtomSep.LinuxMemFrag → Prop}
    (hfd : args.a0.truncate 32 = 0#32)
    (hs : AtomSep.LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead)
            args (fBuf • AtomSep.LinuxMemFrag.fragStdin rem) onExit onOom post) :
    AtomSep.LinuxSyscallStep env AsmCore.execReadRel
      args (fBuf • AtomSep.LinuxMemFrag.fragStdin rem) onExit onOom post :=
  linuxSyscallStep_execReadRel_of_execRead (fun m os hrel => by
    obtain ⟨pos, hfd0, _, _, _⟩ := AtomSep.linuxMemRel_stdin_full (AtomSep.linuxMemRel_mono_right hrel)
    have hlook := fs_lookupFd_eq_ok_of_fds (rawFd := 0#32) (by decide)
      (by simpa [show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl] using hfd0)
    rw [hfd, hlook]; rfl) hs

private local instance : Std.Associative (α := AtomSep.LinuxMemFrag) ORA.op :=
  ⟨fun _ _ _ => ORA.assoc.symm⟩
private local instance : Std.Commutative (α := AtomSep.LinuxMemFrag) ORA.op :=
  ⟨fun _ _ => ORA.comm⟩

theorem bi_exists_intro_of {α : Sort _} {P : UPred X86WorldUR} {Q : α → UPred X86WorldUR}
    (x : α) (h : P ⊢ Q x) : P ⊢ iprop(∃ y, Q y) :=
  h.trans (BI.exists_intro x)

theorem bi_exists_intro_pure {α : Sort _} {P : UPred X86WorldUR}
    {φ : α → Prop} {Q : α → UPred X86WorldUR}
    (x : α) (hφ : φ x) (h : P ⊢ Q x) : P ⊢ iprop(∃ y, ⌜φ y⌝ ∗ Q y) :=
  (pure_sep_intro_l hφ h).trans (BI.exists_intro (Ψ := fun y => iprop(⌜φ y⌝ ∗ Q y)) x)

theorem bi_or_l_of {P Q R : UPred X86WorldUR} (h : P ⊢ Q) : P ⊢ iprop(Q ∨ R) :=
  h.trans BI.or_intro_l

theorem bi_or_r_of {P Q R : UPred X86WorldUR} (h : P ⊢ R) : P ⊢ iprop(Q ∨ R) :=
  h.trans BI.or_intro_r

/-! ## 3. Minimal `exit`, `exit_group`, & `write` Rules -/

private theorem linuxFragPtsTo_append {addr : BitVec 64} {dq : DFrac}
    {bs1 bs2 : List (BitVec 8)} (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    AtomSep.LinuxMemFrag.fragPtsTo addr dq (bs1 ++ bs2) =
      AtomSep.LinuxMemFrag.fragPtsTo addr dq bs1 •
        AtomSep.LinuxMemFrag.fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2 :=
  congrArg toLinux (fragPtsTo_append hlen)

private theorem canWrite_prefix_local {m : X86.Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.canWrite addr n = true) : m.canWrite addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [AsmCore.Mem.canWrite, AsmCore.Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

theorem step_syscall_read_stdin_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {oldBs rem : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_read)
    (hfd : (rb.regs.get .rdi).truncate 32 = 0#32)
    (hcnt : (rb.regs.get .rdx).toNat ≤ oldBs.length)
    (hmax : (rb.regs.get .rdx).toNat ≤ AsmCore.MAX_RW_COUNT)
    (hva : (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let chunk := rem.take (rb.regs.get .rdx).toNat
    SyscallStepObligation onExit oom onFault pc rb
      (fragPtsTo (rb.regs.get .rsi) (.own 1) oldBs ⊙ fragStdin rem)
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb (BitVec.ofNat 64 chunk.length) ∗
          ownFrag (fragPtsTo (rb.regs.get .rsi) (.own 1) (chunk ++ oldBs.drop chunk.length) ⊙
            fragStdin (rem.drop chunk.length))))) := by
  intro chunk
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.execReadRel) hnr (fun _ _ h => syscall_standard_read h)
    (linuxSyscallStep_execReadRel_of_stdin_right hfd ?_)
  refine AtomSep.LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hBufRel := AtomSep.linuxMemRel_mono_left hrel
  have hlen64 := AtomSep.linuxMemRel_ptsTo_len_le hBufRel
  have hcwFull := (AtomSep.linuxMemRel_ptsTo_canWrite_full hBufRel).2
  obtain ⟨pos, hfd0, hposEq, hq, hdrop⟩ := AtomSep.linuxMemRel_stdin_full (AtomSep.linuxMemRel_mono_right hrel)
  have hchunkLeCount : chunk.length ≤ (rb.regs.get .rdx).toNat := by
    simp only [chunk, List.length_take]; omega
  have hchunkLeOld : chunk.length ≤ oldBs.length := Nat.le_trans hchunkLeCount hcnt
  have hcwChunk : m.canWrite (rb.regs.get .rsi) chunk.length = true :=
    canWrite_prefix_local hchunkLeOld hcwFull
  have hmin : min (rb.regs.get .rdx).toNat AsmCore.MAX_RW_COUNT = (rb.regs.get .rdx).toNat :=
    Nat.min_eq_left hmax
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : ((0#32 : BitVec 32).zeroExtend 64) = 0#64 := by decide
  have hnotgt : ¬ (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat >
      x86SyscallEnv.abi.userVaLimit.toNat := by
    change ¬ (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat > X86_USER_VA_LIMIT.toNat
    omega
  have hdir : (AsmCore.FdKind.stdio == AsmCore.FdKind.localDir) = false := rfl
  have hlf : (AsmCore.FdKind.stdio == AsmCore.FdKind.localFile) = false := rfl
  have hst : (AsmCore.FdKind.stdio == AsmCore.FdKind.stdio) = true := rfl
  have hlook0 : os.fs.lookupFd 0#32 = .ok (0#64, AtomSep.stdioStdinFd pos) := by
    have h := fs_lookupFd_eq_ok_of_fds hslt (h0eq.symm ▸ hfd0)
    rwa [h0eq] at h
  by_cases hempty : (rem.isEmpty && decide ((rb.regs.get .rdx).toNat > 0)) = true
  · have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
    have hchunkNil : chunk = [] := by simp [chunk, hremNil]
    have hres : AsmCore.execRead x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
        AsmCore.SyscallResult.retVal m os 0#64 := by
      unfold AsmCore.execRead
      simp only [x86ArgsOfRegs, hfd, hlook0, AtomSep.stdioStdinFd, AsmCore.FdAccessMode.canRead,
        hdir, hlf, hst, show (AsmCore.FdKind.stdio == .oPath) = false from rfl,
        show (AsmCore.FdKind.stdio == .memfd) = false from rfl,
        hnotgt, decide_false, Bool.or_true, Bool.or_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, hposEq, hdrop]
      change (if (rem.isEmpty && decide ((rb.regs.get .rdx).toNat > 0)) = true then _ else _) = _
      simp only [hempty, ↓reduceIte, hq]
      have hcw0 : m.canWrite (rb.regs.get .rsi) 0 = true := rfl
      simp only [hcw0, ↓reduceIte]
    rw [hres]
    refine ⟨AtomSep.keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
      AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) (chunk ++ oldBs.drop chunk.length) •
        AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length),
      ?_, by simp [hchunkNil, AsmCore.SyscallResult.retVal], rfl⟩
    intro frame hfr
    rw [hchunkNil] at *
    simpa only [AsmCore.SyscallResult.retVal, List.nil_append, List.length_nil, List.drop_zero,
      fragPtsTo, fragStdin, ofLinux] using hfr
  · have hres : AsmCore.execRead x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
        AsmCore.SyscallResult.retVal
          (m.writeBytes (rb.regs.get .rsi) chunk)
          ((os.setFs ((os.fs.setStdinPos (pos + chunk.length)).setFd 0#64
            (some (AtomSep.stdioStdinFd (pos + chunk.length))))).appendTrace
            (AsmCore.TraceEvent.ofStdinBytes chunk))
          (BitVec.ofNat 64 chunk.length) := by
      unfold AsmCore.execRead
      simp only [x86ArgsOfRegs, hfd, hlook0, AtomSep.stdioStdinFd, AsmCore.FdAccessMode.canRead,
        hdir, hlf, hst, show (AsmCore.FdKind.stdio == .oPath) = false from rfl,
        show (AsmCore.FdKind.stdio == .memfd) = false from rfl,
        hnotgt, decide_false, Bool.or_true, Bool.or_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, hposEq, hdrop]
      change (if (rem.isEmpty && decide ((rb.regs.get .rdx).toNat > 0)) = true then _ else _) = _
      simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      change (if m.canWrite (rb.regs.get .rsi) chunk.length then _ else _) = _
      simp only [hcwChunk, ↓reduceIte]
      rfl
    rw [hres]
    have htakeLen : (oldBs.take chunk.length).length = chunk.length :=
      List.length_take_of_le hchunkLeOld
    have hsumOld : (oldBs.take chunk.length).length + (oldBs.drop chunk.length).length ≤ 2 ^ 64 := by
      rw [← List.length_append, List.take_append_drop]; exact hlen64
    have hsumNew : chunk.length + (oldBs.drop chunk.length).length ≤ 2 ^ 64 := by
      rw [List.length_drop]; omega
    have hsplitOld : AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) oldBs =
        AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) (oldBs.take chunk.length) •
          AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi + BitVec.ofNat 64 chunk.length) (.own 1)
            (oldBs.drop chunk.length) := by
      have h := linuxFragPtsTo_append (addr := rb.regs.get .rsi) (dq := .own 1)
        (bs1 := oldBs.take chunk.length) (bs2 := oldBs.drop chunk.length) hsumOld
      rwa [List.take_append_drop, htakeLen] at h
    have hmergeNew : AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1)
          (chunk ++ oldBs.drop chunk.length) =
        AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk •
          AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi + BitVec.ofNat 64 chunk.length) (.own 1)
            (oldBs.drop chunk.length) :=
      linuxFragPtsTo_append hsumNew
    refine ⟨AtomSep.LinuxMem.writeBytes_keepsFrozen hcwChunk, rfl, rfl, rfl,
      AtomSep.LinuxMem.writeBytes_userVaMapped hvaM (rb.regs.get .rsi) chunk, hsig,
      AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) (chunk ++ oldBs.drop chunk.length) •
        AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length),
      ?_, rfl, rfl⟩
    intro frame hfr
    let tailF := AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi + BitVec.ofNat 64 chunk.length)
      (.own 1) (oldBs.drop chunk.length)
    have h1 : AtomSep.LinuxMemRel x86SyscallEnv.cfg m os
        (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) (oldBs.take chunk.length) •
          (tailF • (AtomSep.LinuxMemFrag.fragStdin rem • frame))) := by
      have heq :
          (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) oldBs •
            AtomSep.LinuxMemFrag.fragStdin rem) • frame =
          AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) (oldBs.take chunk.length) •
            (tailF • (AtomSep.LinuxMemFrag.fragStdin rem • frame)) := by
        rw [hsplitOld]; simp only [← ORA.assoc]; rfl
      exact heq ▸ hfr
    have h2 := AtomSep.linuxMemRel_upd_ptsTo_writeBytes htakeLen h1
    have h3 : AtomSep.LinuxMemRel x86SyscallEnv.cfg (m.writeBytes (rb.regs.get .rsi) chunk) os
        (AtomSep.LinuxMemFrag.fragStdin rem •
          (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk • (tailF • frame))) := by
      have heq :
          AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk •
              (tailF • (AtomSep.LinuxMemFrag.fragStdin rem • frame)) =
          AtomSep.LinuxMemFrag.fragStdin rem •
              (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk • (tailF • frame)) := by
        rw [ORA.assoc (x := tailF), ORA.comm (x := tailF) (y := AtomSep.LinuxMemFrag.fragStdin rem),
          ← ORA.assoc, ORA.assoc,
          ORA.comm (x := AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk)
            (y := AtomSep.LinuxMemFrag.fragStdin rem),
          ← ORA.assoc]
      exact heq ▸ h2
    have hdrop' : os.fs.stdin.drop (pos + chunk.length) = rem.drop chunk.length := by
      rw [← List.drop_drop, hdrop]
    have h4 := AtomSep.linuxMemRel_upd_stdin_pos (chunk := chunk) (pos' := pos + chunk.length) hdrop' h3
    have heq4 :
        AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length) •
            (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk • (tailF • frame)) =
        (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) (chunk ++ oldBs.drop chunk.length) •
            AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length)) • frame := by
      rw [hmergeNew]
      change AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length) •
          (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk • (tailF • frame)) =
        ((AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk • tailF) •
          AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length)) • frame
      rw [ORA.assoc,
        ORA.comm (x := AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length))
          (y := AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rsi) (.own 1) chunk),
        ← ORA.assoc, ORA.assoc (x := AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length)),
        ORA.comm (x := AtomSep.LinuxMemFrag.fragStdin (rem.drop chunk.length)) (y := tailF),
        ORA.assoc, ORA.assoc]
    exact heq4 ▸ h4

theorem step_syscall_read_stdin_eof_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_read)
    (hfd : (rb.regs.get .rdi).truncate 32 = 0#32)
    (hva : (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    SyscallStepObligation onExit oom onFault pc rb (fragStdin [])
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (fragStdin [])))) := by
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.execReadRel) hnr (fun _ _ h => syscall_standard_read h)
    (linuxSyscallStep_execReadRel_of_execRead (fun m os hrel => by
      obtain ⟨_, hfd0, _, _, _⟩ := AtomSep.linuxMemRel_stdin_full hrel
      have hlook := fs_lookupFd_eq_ok_of_fds (rawFd := 0#32) (by decide)
        (by simpa [show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl] using hfd0)
      simp only [x86ArgsOfRegs, hfd, hlook]; rfl) ?_)
  refine AtomSep.LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  obtain ⟨pos, hfd0, hposEq, hq, hdrop⟩ := AtomSep.linuxMemRel_stdin_full hrel
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : ((0#32 : BitVec 32).zeroExtend 64) = 0#64 := by decide
  have hlook0 : os.fs.lookupFd 0#32 = .ok (0#64, AtomSep.stdioStdinFd pos) := by
    have h := fs_lookupFd_eq_ok_of_fds hslt (h0eq.symm ▸ hfd0)
    rwa [h0eq] at h
  have hnotgt : ¬ (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat >
      x86SyscallEnv.abi.userVaLimit.toNat := by
    change ¬ (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat > X86_USER_VA_LIMIT.toNat
    omega
  have hdir : (AsmCore.FdKind.stdio == AsmCore.FdKind.localDir) = false := rfl
  have hlf : (AsmCore.FdKind.stdio == AsmCore.FdKind.localFile) = false := rfl
  have hst : (AsmCore.FdKind.stdio == AsmCore.FdKind.stdio) = true := rfl
  by_cases hposN : min (rb.regs.get .rdx).toNat AsmCore.MAX_RW_COUNT > 0
  · have hres : AsmCore.execRead x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
        AsmCore.SyscallResult.retVal m os 0#64 := by
      unfold AsmCore.execRead
      simp only [x86ArgsOfRegs, hfd, hlook0, AtomSep.stdioStdinFd, AsmCore.FdAccessMode.canRead,
        hdir, hlf, hst, show (AsmCore.FdKind.stdio == .oPath) = false from rfl,
        show (AsmCore.FdKind.stdio == .memfd) = false from rfl,
        hnotgt, decide_false, Bool.or_true, Bool.or_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hposEq, hdrop,
        List.isEmpty_nil, hposN, decide_true, hq]
      have hcw0 : m.canWrite (rb.regs.get .rsi) 0 = true := rfl
      simp only [hcw0, ↓reduceIte]
    rw [hres]
    exact ⟨AtomSep.keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
      AtomSep.LinuxMemFrag.fragStdin [], fun _ hfr => hfr, rfl, rfl⟩
  · have hres : AsmCore.execRead x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
        AsmCore.SyscallResult.retVal m
          ((os.setFs ((os.fs.setStdinPos pos).setFd 0#64
            (some (AtomSep.stdioStdinFd pos)))).appendTrace (AsmCore.TraceEvent.ofStdinBytes [])) 0#64 := by
      unfold AsmCore.execRead
      simp only [x86ArgsOfRegs, hfd, hlook0, AtomSep.stdioStdinFd, AsmCore.FdAccessMode.canRead,
        hdir, hlf, hst, show (AsmCore.FdKind.stdio == .oPath) = false from rfl,
        show (AsmCore.FdKind.stdio == .memfd) = false from rfl,
        hnotgt, decide_false, Bool.or_true, Bool.or_false, Bool.and_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hposEq, hdrop,
        List.isEmpty_nil, hposN, List.take_nil, List.length_nil, Nat.add_zero]
      have hcw0 : m.canWrite (rb.regs.get .rsi) 0 = true := rfl
      simp only [hcw0, AsmCore.Mem.writeBytes, ↓reduceIte]
    rw [hres]
    refine ⟨AtomSep.keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
      AtomSep.LinuxMemFrag.fragStdin [], fun frame hfr => ?_, rfl, rfl⟩
    exact AtomSep.linuxMemRel_upd_stdin_pos (chunk := []) (pos' := pos) hdrop hfr

theorem step_syscall_arch_prctl_set_fs_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {oldFs : BitVec 64}
    (hnr : rb.regs.get .rax = __NR_arch_prctl)
    (hcode : (rb.regs.get .rdi).truncate 32 = 0x1002#32)
    (hva : (rb.regs.get .rsi).toNat < X86_USER_VA_LIMIT.toNat) :
    SyscallStepObligation onExit oom onFault pc rb (fragFsBase oldFs)
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (fragFsBase (rb.regs.get .rsi))))) := by
  intro s hrun hrip hrb hrel
  have hrax : (syscallPreState s).readReg64 .rax = __NR_arch_prctl := by
    rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = _; rw [hrb]; exact hnr
  have hrdi : ((syscallPreState s).readReg64 .rdi).truncate 32 = 0x1002#32 := by
    have h1 : (syscallPreState s).readReg64 .rdi = (X86Regs.ofState s).regs.get .rdi := rfl
    rw [h1, hrb]; exact hcode
  have hrsi : (syscallPreState s).readReg64 .rsi = rb.regs.get .rsi := by
    have h1 : (syscallPreState s).readReg64 .rsi = (X86Regs.ofState s).regs.get .rsi := rfl
    rw [h1, hrb]
  have hrcx : (syscallPreState s).readReg64 .rcx = pc + 2#64 := by
    unfold syscallPreState
    simp only [CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set, hrip]
  let sDet : X86.State :=
    (((syscallPreState s).setFsBase (rb.regs.get .rsi)).writeReg64 .rax 0#64).setRip (pc + 2#64)
  have hexec : X86.execArchPrctl (syscallPreState s) = sDet := by
    unfold X86.execArchPrctl
    rw [hrdi, hrsi, hrcx]
    have hcodeEq : ((0x1002#32 : BitVec 32).zeroExtend 64 == ARCH_SET_FS) = true := by decide
    have hnotge : ¬ (rb.regs.get .rsi).toNat ≥ X86_USER_VA_LIMIT.toNat := by omega
    simp only [hcodeEq, hnotge, ↓reduceIte]
    rfl
  have hdet : ∀ t, X86.Syscall.standard (syscallPreState s) t ↔ t = sDet := fun t => by
    rw [syscall_standard_arch_prctl hrax, hexec]
  have hmem : sDet.mem = s.mem := rfl
  have hstat : sDet.status = .Running := hrun
  have hsIff : ∀ sNext, evalSvcRel X86.Syscall.standard (syscallPreState s) sNext ↔
      ∃ rcx' r11' : BitVec 64, sNext = (sDet.writeReg64 .rcx rcx').writeReg64 .r11 r11' :=
    fun sNext => evalSvcRel_iff_of_det hdet (fun _ _ => by rw [hmem]; rfl)
  refine ⟨⟨(sDet.writeReg64 .rcx 0#64).writeReg64 .r11 0#64, (hsIff _).mpr ⟨0#64, 0#64, rfl⟩⟩,
    fun sNext hsNext => ?_⟩
  rcases (hsIff sNext).mp hsNext with ⟨rcx', r11', rfl⟩
  let sPost := (sDet.writeReg64 .rcx rcx').writeReg64 .r11 r11'
  have hmemP : sPost.mem = s.mem := rfl
  have hosP : sPost.os = s.os := rfl
  have hfsP : sPost.fsBase = rb.regs.get .rsi := rfl
  have hgsP : sPost.gsBase = s.gsBase := rfl
  have hripP : sPost.rip = pc + 2#64 := rfl
  have hregs' : X86Regs.ofState sPost = afterSyscallRegs rb rcx' r11' 0#64 := by
    unfold sPost sDet syscallPreState afterSyscallRegs
    simp only [CpuState.setFsBase, CpuState.writeReg64, CpuState.setRip, hrip]
    cases hrb; rfl
  refine Or.inr (Or.inr (Or.inr ⟨hstat,
    fragRegs (afterSyscallRegs rb rcx' r11' 0#64) ⊙ fragFsBase (rb.regs.get .rsi), ?_, ?_⟩))
  · intro frame hfr
    obtain ⟨hvaIn, hsigIn, hregIn, hfsIn, hgsIn, hcpuIn, hmxIn, hlinIn⟩ := hfr
    have hframeRegs : frame.regs = none := by
      cases hfrR : frame.regs with
      | none => rfl
      | some _ =>
        have hbad : ((fragCodeAt pc syscallBytes ⊙ (fragRegs rb ⊙ fragFsBase oldFs)) ⊙ frame).regs =
            some .invalid := by
          change ((none : Option (Excl (AtomSep.DiscreteVal X86Regs))) ⊙
            (some (Excl.excl ⟨rb⟩) ⊙ none)) ⊙ frame.regs = _
          rw [hfrR]; rfl
        rw [hbad] at hregIn
        exact False.elim hregIn
    have hframeFs : frame.fsBase = none := by
      cases hfrF : frame.fsBase with
      | none => rfl
      | some p =>
        rcases p with ⟨dq2, ag2⟩
        have hfsOp : ((fragCodeAt pc syscallBytes ⊙ (fragRegs rb ⊙ fragFsBase oldFs)) ⊙ frame).fsBase =
            some (DFrac.own 1 ⊙ dq2, toAgree (AtomSep.DiscreteVal.mk oldFs) ⊙ ag2) := by
          change ((none : Option (DFrac × Agree (AtomSep.DiscreteVal (BitVec 64)))) ⊙
            (none ⊙ some (DFrac.own 1, toAgree ⟨oldFs⟩))) ⊙ frame.fsBase = _
          rw [hfrF]; rfl
        rw [hfsOp] at hfsIn
        exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hfsIn.1.validN)
    refine ⟨by change X86UserVaMapped sPost.mem; rw [hmemP]; exact hvaIn,
      by change AtomSep.SigStateInvCore sPost.os; rw [hosP]; exact hsigIn,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hregsEq : ((fragRegs (afterSyscallRegs rb rcx' r11' 0#64) ⊙
          fragFsBase (rb.regs.get .rsi)) ⊙ frame).regs =
          some (.excl ⟨afterSyscallRegs rb rcx' r11' 0#64⟩) := by
        change ((some (Excl.excl (AtomSep.DiscreteVal.mk (afterSyscallRegs rb rcx' r11' 0#64))) :
          Option (Excl (AtomSep.DiscreteVal X86Regs))) ⊙ none) ⊙ frame.regs = _
        rw [hframeRegs]; rfl
      rw [hregsEq]; exact hregs'
    · have hfsEq : ((fragRegs (afterSyscallRegs rb rcx' r11' 0#64) ⊙
          fragFsBase (rb.regs.get .rsi)) ⊙ frame).fsBase =
          some (DFrac.own 1, toAgree ⟨rb.regs.get .rsi⟩) := by
        change ((none : Option (DFrac × Agree (AtomSep.DiscreteVal (BitVec 64)))) ⊙
          some (DFrac.own 1, toAgree ⟨rb.regs.get .rsi⟩)) ⊙ frame.fsBase = _
        rw [hframeFs]; rfl
      rw [hfsEq]
      change AtomSep.DfracAgreeOptRel sPost.fsBase _
      rw [hfsP]
      exact ⟨Iris.DFrac.valid_own_one, rfl⟩
    · have hgsEq : ((fragRegs (afterSyscallRegs rb rcx' r11' 0#64) ⊙
          fragFsBase (rb.regs.get .rsi)) ⊙ frame).gsBase = frame.gsBase := by
        change ((none : Option (Excl (AtomSep.DiscreteVal (BitVec 64)))) ⊙ none) ⊙ frame.gsBase = _; rfl
      have hgsEqIn : ((fragCodeAt pc syscallBytes ⊙ (fragRegs rb ⊙ fragFsBase oldFs)) ⊙ frame).gsBase =
          frame.gsBase := by
        change ((none : Option (Excl (AtomSep.DiscreteVal (BitVec 64)))) ⊙ (none ⊙ none)) ⊙ frame.gsBase = _; rfl
      rw [hgsEq]
      change AtomSep.ExclOptRel (fun v => sPost.gsBase = v) _
      rw [hgsP]; rw [hgsEqIn] at hgsIn; exact hgsIn
    · exact hcpuIn
    · exact hmxIn
    · have hlinOut : ((fragRegs (afterSyscallRegs rb rcx' r11' 0#64) ⊙
          fragFsBase (rb.regs.get .rsi)) ⊙ frame).linux = frame.linux := by
        simp only [X86MachineFrag.op_linux, fragRegs, fragFsBase, fragFsBaseAt,
          AtomSep.LinuxMemFrag.empty_op]
      have hlinIn' : ((fragCodeAt pc syscallBytes ⊙ (fragRegs rb ⊙ fragFsBase oldFs)) ⊙ frame).linux =
          AtomSep.LinuxMemFrag.fragCodeAt pc syscallBytes ⊙ frame.linux := by
        simp only [X86MachineFrag.op_linux, fragCodeAt, fragRegs, fragFsBase, fragFsBaseAt, ofLinux,
          AtomSep.LinuxMemFrag.op_empty]
      rw [hlinOut]
      change AtomSep.LinuxMemRel _ sPost.mem sPost.os _
      rw [hmemP, hosP]
      rw [hlinIn'] at hlinIn
      exact AtomSep.linuxMemRel_mono_right hlinIn
  · rw [ownFrag_op]
    exact pure_sep_intro_l hripP (BI.sep_mono_left (ownFragAfterSyscall_intro rb rcx' r11' 0#64))

theorem step_syscall_set_tid_address_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_set_tid_address) :
    ReachesRaw X86.Program.pureMem onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc syscallBytes) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗ ownFragAfterSyscall rb AsmCore.SIM_TID)) :=
  step_syscall_regs_only_prog rfl fun s _ _ hrb sRaw => by
    have hrax : (syscallPreState s).readReg64 .rax = __NR_set_tid_address := by
      rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = _; rw [hrb]; exact hnr
    exact syscall_standard_set_tid_address hrax

theorem step_syscall_getpid_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_getpid) :
    ReachesRaw X86.Program.pureMem onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc syscallBytes) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗ ownFragAfterSyscall rb AsmCore.SIM_TID)) :=
  step_syscall_regs_only_prog rfl fun s _ _ hrb sRaw => by
    have hrax : (syscallPreState s).readReg64 .rax = __NR_getpid := by
      rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = _; rw [hrb]; exact hnr
    exact syscall_standard_getpid hrax

theorem step_syscall_gettid_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_gettid) :
    ReachesRaw X86.Program.pureMem onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc syscallBytes) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗ ownFragAfterSyscall rb AsmCore.SIM_TID)) :=
  step_syscall_regs_only_prog rfl fun s _ _ hrb sRaw => by
    have hrax : (syscallPreState s).readReg64 .rax = __NR_gettid := by
      rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = _; rw [hrb]; exact hnr
    exact syscall_standard_gettid hrax

theorem step_syscall_futex_wake_private_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_futex)
    (hop : ((rb.regs.get .rsi).truncate 32 &&& 0xffffff7f#32) = AsmCore.FUTEX_WAKE)
    (hpriv : ((rb.regs.get .rsi).truncate 32 &&& AsmCore.FUTEX_PRIVATE_FLAG) ≠ 0#32)
    (halign : (rb.regs.get .rdi).toNat % 4 = 0)
    (hva : (rb.regs.get .rdi).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat) :
    ReachesRaw X86.Program.pureMem onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc syscallBytes) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗ ownFragAfterSyscall rb 0#64)) :=
  step_syscall_regs_only_prog rfl fun s _ _ hrb sRaw => by
    have hrax : (syscallPreState s).readReg64 .rax = __NR_futex := by
      rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = _; rw [hrb]; exact hnr
    change X86.Syscall.standard (syscallPreState s) sRaw ↔ _
    rw [syscall_standard_futex hrax]
    have hargs : x86Args (syscallPreState s) = x86ArgsOfRegs rb := by
      rw [x86Args_syscallPreState, x86Args_of_regs_eq hrb]
    have hpb : ((rb.regs.get .rsi).truncate 32 &&& AsmCore.FUTEX_PRIVATE_FLAG != 0#32) = true :=
      bne_iff_ne.mpr hpriv
    unfold liftHandler
    rw [hargs]
    change sRaw = applySyscallResult (syscallPreState s) (AsmCore.execFutex x86Abi (x86ArgsOfRegs rb) s.mem s.os) ↔ _
    unfold AsmCore.execFutex
    simp only [x86ArgsOfRegs, x86Abi, hop, halign, hva, hpb, bne_self_eq_false, decide_true,
      Bool.not_true, Bool.false_eq_true, Bool.true_or, ↓reduceIte]

theorem step_syscall_brk_query_any_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_brk)
    (h0 : rb.regs.get .rdi = 0#64) :
    ReachesRaw X86.Program.pureMem onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc syscallBytes) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (∃ curBrk : BitVec 64, ownFragAfterSyscall rb curBrk))) := by
  refine step_svc_raw_general (prog := X86.Program.pureMem) rfl (by decide) (by decide) decode_syscallBytes
    fun s hrun hrip hrel => ?_
  have hrb : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  have hrax : (syscallPreState s).readReg64 .rax = __NR_brk := by
    rw [rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = _; rw [hrb]; exact hnr
  have hargs : x86Args (syscallPreState s) = x86ArgsOfRegs rb := by
    rw [x86Args_syscallPreState, x86Args_of_regs_eq hrb]
  let r := AsmCore.SyscallResult.retVal s.mem s.os s.os.brk
  let sDet := applySyscallResult (syscallPreState s) r
  have hdet : ∀ t, X86.Syscall.standard (syscallPreState s) t ↔ t = sDet := fun t => by
    rw [syscall_standard_brk hrax]
    unfold liftHandler
    rw [hargs]
    change t = applySyscallResult (syscallPreState s) (AsmCore.execBrk x86Abi (x86ArgsOfRegs rb) s.mem s.os) ↔ _
    simp only [AsmCore.execBrk, x86ArgsOfRegs, h0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rfl
  obtain ⟨hmem, hos, hstat, hfs, hgs, hcpu, hmx⟩ := applySyscallResult_fields (syscallPreState s) r
  have hsIff : ∀ sNext, evalSvcRel X86.Syscall.standard (syscallPreState s) sNext ↔
      ∃ rcx' r11' : BitVec 64, sNext = (sDet.writeReg64 .rcx rcx').writeReg64 .r11 r11' :=
    fun sNext => evalSvcRel_iff_of_det hdet (fun _ _ => by rw [hmem]; rfl)
  refine ⟨⟨(sDet.writeReg64 .rcx 0#64).writeReg64 .r11 0#64, (hsIff _).mpr ⟨0#64, 0#64, rfl⟩⟩,
    fun sNext hsNext => ?_⟩
  rcases (hsIff sNext).mp hsNext with ⟨rcx', r11', rfl⟩
  obtain ⟨hrip', hregs'⟩ := applySyscallResult_running_regs (r := r) rcx' r11' hrip hrb rfl rfl
  refine Or.inr (Or.inr (Or.inr ⟨hstat, fragRegs (afterSyscallRegs rb rcx' r11' s.os.brk), ?_, ?_⟩))
  · intro frame hfr
    have hupd := x86WorldRel_update_regs_only (s := s)
      (s' := (sDet.writeReg64 .rcx rcx').writeReg64 .r11 r11') hmem hfs hgs hos rfl hfr hcpu
      (by change sDet.mxcsr &&& _ = _; rw [hmx]; rfl)
    rw [hregs'] at hupd; exact hupd
  · rw [hrip']
    exact pure_sep_intro_l rfl
      ((ownFragAfterSyscall_intro rb rcx' r11' s.os.brk).trans
        (BI.exists_intro (Ψ := fun curBrk => ownFragAfterSyscall rb curBrk) s.os.brk))

/-! ## 4. Pure Memory `writeBytes` / `write32` / `write64` / `write128` Bridges -/

theorem writeBytes_perm (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a :=
  AtomSep.LinuxMem.writeBytes_perm m base bs a

theorem writeBytes_anon (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).isAnon a = m.isAnon a :=
  AtomSep.LinuxMem.writeBytes_anon m base bs a

theorem writeBytes_cells_out (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    {a : BitVec 64} (hlen : bs.length ≤ 2 ^ 64) (hout : ¬ (a - base).toNat < bs.length) :
    (m.writeBytes base bs).cells a = m.cells a :=
  AtomSep.LinuxMem.writeBytes_cells_out m base bs hlen hout

theorem writeBytes_in (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    ∀ (i : Nat) (hi : i < bs.length),
      (m.writeBytes base bs).isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i]'hi :=
  AtomSep.LinuxMem.writeBytes_in m base bs hlen

theorem write32_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (val : BitVec 32) :
    m.write32 addr val = m.writeBytes addr (AsmCore.leBytes32 val) := by
  unfold AsmCore.Mem.write32 AsmCore.leBytes32
  have h0 : addr + 0#64 = addr := by bv_omega
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h3 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  simp only [AsmCore.Mem.writeBytes, h0, h2, h3]

theorem write64_eq_writeBytes (m : X86.Memory) (addr val : BitVec 64) :
    m.write64 addr val = m.writeBytes addr (AsmCore.leBytes64 val) := by
  unfold AsmCore.Mem.write64 AsmCore.leBytes64
  have h0 : addr + 0#64 = addr := by bv_omega
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h3 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  have h4 : addr + 3#64 + 1#64 = addr + 4#64 := by bv_omega
  have h5 : addr + 4#64 + 1#64 = addr + 5#64 := by bv_omega
  have h6 : addr + 5#64 + 1#64 = addr + 6#64 := by bv_omega
  have h7 : addr + 6#64 + 1#64 = addr + 7#64 := by bv_omega
  simp only [AsmCore.Mem.writeBytes, h0, h2, h3, h4, h5, h6, h7]

theorem write128_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (val : BitVec 128) :
    m.write128 addr val = m.writeBytes addr (AsmCore.leBytes128 val) := by
  unfold AsmCore.Mem.write128 AsmCore.leBytes128
  simp only [write64_eq_writeBytes]
  have hcat : ∀ (m0 : X86.Memory) (a : BitVec 64) (l1 l2 : List (BitVec 8)),
      m0.writeBytes a (l1 ++ l2) = (m0.writeBytes a l1).writeBytes (a + BitVec.ofNat 64 l1.length) l2 := by
    intro m0 a l1 l2
    induction l1 generalizing m0 a with
    | nil => simp [AsmCore.Mem.writeBytes]
    | cons b tl ih =>
      simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons, ih]
      congr 1
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 1 + BitVec.ofNat 64 tl.length = BitVec.ofNat 64 (tl.length + 1)
      rw [← BitVec.ofNat_add, Nat.add_comm]
  rw [hcat]
  simp only [AsmCore.leBytes64, List.length_cons, List.length_nil]

/-! ## 5. Extended `X86.Syscall.standard` Dispatch Lemmas -/

theorem syscall_standard_mmap {s s' : X86.State} (h : s.readReg64 .rax = __NR_mmap) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execMmapRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_mprotect {s s' : X86.State} (h : s.readReg64 .rax = __NR_mprotect) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execMprotect s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_munmap {s s' : X86.State} (h : s.readReg64 .rax = __NR_munmap) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execMunmap s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_mremap {s s' : X86.State} (h : s.readReg64 .rax = __NR_mremap) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execMremapRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_madvise {s s' : X86.State} (h : s.readReg64 .rax = __NR_madvise) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execMadviseRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_rt_sigaction {s s' : X86.State} (h : s.readReg64 .rax = __NR_rt_sigaction) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execRtSigaction s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_rt_sigprocmask {s s' : X86.State} (h : s.readReg64 .rax = __NR_rt_sigprocmask) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execRtSigprocmask s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_sigaltstack {s s' : X86.State} (h : s.readReg64 .rax = __NR_sigaltstack) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execSigaltstack s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_tkill {s s' : X86.State} (h : s.readReg64 .rax = __NR_tkill) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execTkill s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_tgkill {s s' : X86.State} (h : s.readReg64 .rax = __NR_tgkill) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execTgkill s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_ioctl {s s' : X86.State} (h : s.readReg64 .rax = __NR_ioctl) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execIoctl s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_fcntl {s s' : X86.State} (h : s.readReg64 .rax = __NR_fcntl) : X86.Syscall.standard s s' ↔ s' = liftHandler AsmCore.execFcntl s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_poll {s s' : X86.State} (h : s.readReg64 .rax = __NR_poll) : X86.Syscall.standard s s' ↔ s' = liftHandler X86.execPoll s := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_ppoll {s s' : X86.State} (h : s.readReg64 .rax = __NR_ppoll) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execPpollRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_clock_gettime {s s' : X86.State} (h : s.readReg64 .rax = __NR_clock_gettime) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execClockGettimeRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_getrandom {s s' : X86.State} (h : s.readReg64 .rax = __NR_getrandom) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execGetrandomRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl
theorem syscall_standard_sched_getaffinity {s s' : X86.State} (h : s.readReg64 .rax = __NR_sched_getaffinity) : X86.Syscall.standard s s' ↔ liftRel AsmCore.execSchedGetaffinityRel s s' := by unfold X86.Syscall.standard X86.Syscall.dispatch; rw [h]; rfl



/-! ## 8. I/O, Poll, & Oracle Syscall Step Rules (`ioctl`, `fcntl`, `poll`, `ppoll`, `clock_gettime`, `getrandom`, `sched_getaffinity`) -/

theorem step_syscall_ioctl_neg_ebadf_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_ioctl)
    (hneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = true) :
    SyscallStepObligation onExit oom onFault pc rb (ofLinux {})
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb (-AsmCore.EBADF) ∗
          ownFrag (ofLinux {})))) :=
  syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn AsmCore.execIoctl) hnr
    (fun _ _ h => syscall_standard_ioctl h)
    (AtomSep.LinuxSyscallStep.ofPureRet fun m os _ _ => by
      unfold AsmCore.execIoctl AsmCore.FsState.lookupFd AsmCore.FsState.lookupFdSlot
      simp only [x86ArgsOfRegs, hneg, ↓reduceIte]; rfl)

theorem step_syscall_ioctl_cloexec_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {fd : BitVec 64} {desc : AsmCore.FdEntry}
    (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false)
    (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIOCLEX_W32 ∨
            (rb.regs.get .rsi).truncate 32 = AsmCore.FIONCLEX_W32) :
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd (.own 1) desc))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd (.own 1)
            { desc with cloexec := (rb.regs.get .rsi).truncate 32 == AsmCore.FIOCLEX_W32 }))))) := by
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn AsmCore.execIoctl) hnr
    (fun _ _ h => syscall_standard_ioctl h) ?_
  refine AtomSep.LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsfd := (AtomSep.linuxMemRel_fd_eq_of_ne_stdio
    (by rcases hkind with hk | hk <;> (rw [hk]; decide)) hrel).2.2
  have hlook : os.fs.lookupFd ((rb.regs.get .rdi).truncate 32) = .ok (fd, desc) := by
    have h := fs_lookupFd_eq_ok_of_fds hnonneg (hfd.symm ▸ hsfd)
    rwa [hfd] at h
  have hc : ((rb.regs.get .rsi).truncate 32 == AsmCore.FIOCLEX_W32 ||
      (rb.regs.get .rsi).truncate 32 == AsmCore.FIONCLEX_W32) = true := by
    rcases hcmd with h | h <;> (rw [h]; decide)
  have heq : AsmCore.execIoctl x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
      AsmCore.SyscallResult.retVal m
        (os.setFs (os.fs.setFdCloexec fd ((rb.regs.get .rsi).truncate 32 == AsmCore.FIOCLEX_W32)))
        0#64 := by
    unfold AsmCore.execIoctl
    rcases hkind with hk | hk <;>
      simp only [x86ArgsOfRegs, hlook, hk, hc, Bool.false_eq_true, ↓reduceIte,
        show (AsmCore.FdKind.localFile == .oPath) = false from rfl,
        show (AsmCore.FdKind.localDir == .oPath) = false from rfl]
  rw [heq]
  exact ⟨AtomSep.keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    AtomSep.LinuxMemFrag.fragFdOwn fd (.own 1)
      { desc with cloexec := (rb.regs.get .rsi).truncate 32 == AsmCore.FIOCLEX_W32 },
    fun _ hfr => AtomSep.linuxMemRel_upd_fd_cloexec hfr, rfl, rfl⟩

private theorem linuxStep_ioctl_fionread_uninit
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {rb : X86Regs} {fd : BitVec 64} {dqFd dqFs : DFrac} {desc : AsmCore.FdEntry}
    {tree : AsmCore.FsTree}
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false)
    (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile)
    (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIONREAD_W32) :
    let avail : BitVec 32 :=
      BitVec.ofNat 32 ((tree.inodes desc.ino).map (·.content.size) |>.getD 0) -
        BitVec.ofNat 32 desc.offset
    AtomSep.LinuxSyscallStep x86SyscallEnv (AsmCore.SyscallHandlerRel.ofFn AsmCore.execIoctl)
      (x86ArgsOfRegs rb)
      ((AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc • AtomSep.LinuxMemFrag.fragFsTree dqFs tree) •
        AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) 4)
      onExit (fun _ _ => False)
      (fun ret f => ret = 0#64 ∧
        f = AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
          (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
            AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (AsmCore.leBytes32 avail))) := by
  intro avail
  refine AtomSep.LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsfd := (AtomSep.linuxMemRel_fd_eq_of_ne_stdio (by rw [hkind]; decide)
    (AtomSep.linuxMemRel_mono_left (AtomSep.linuxMemRel_mono_left hrel))).2.2
  have hlook : os.fs.lookupFd ((rb.regs.get .rdi).truncate 32) = .ok (fd, desc) := by
    have h := fs_lookupFd_eq_ok_of_fds hnonneg (hfd.symm ▸ hsfd)
    rwa [hfd] at h
  have htree := (AtomSep.linuxMemRel_fsTree_eq (AtomSep.linuxMemRel_mono_right (AtomSep.linuxMemRel_mono_left hrel))).2
  have hcw4 := (AtomSep.linuxMemRel_ptsToUninit_canWrite (AtomSep.linuxMemRel_mono_right hrel)).2
  have hva4 := AtomSep.va_bound_of_canWriteCore x86VaSlotConfig.vaLimit_le hva (by decide) (by decide) hcw4
  have hvaLim : (rb.regs.get .rdx).toNat + 4 ≤ x86SyscallEnv.abi.userVaLimit.toNat := by
    rw [x86SyscallEnv.vaLimit_eq]; exact hva4
  have hle32_len : ∀ x : BitVec 32, (AsmCore.leBytes32 x).length = 4 := fun _ => rfl
  have hne_clex : (AsmCore.FIONREAD_W32 == AsmCore.FIOCLEX_W32 ||
      AsmCore.FIONREAD_W32 == AsmCore.FIONCLEX_W32) = false := by decide
  have heq : AsmCore.execIoctl x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
      AsmCore.SyscallResult.retVal (m.writeBytes (rb.regs.get .rdx) (AsmCore.leBytes32 avail)) os 0#64 := by
    unfold AsmCore.execIoctl
    simp only [x86ArgsOfRegs, hlook, hcmd, hne_clex,
      hkind, show (AsmCore.FdKind.localFile == .oPath) = false from rfl,
      show (AsmCore.FdKind.localFile == .stdio) = false from rfl,
      show (AsmCore.FdKind.localFile != .localFile) = false from rfl,
      Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hle32_len, hvaLim, decide_true, Bool.not_true, hcw4, htree]
    cases hi : tree.inodes desc.ino <;> simp only [avail, hi] <;> rfl
  rw [heq]
  have hlen4 : (AsmCore.leBytes32 avail).length = 4 := by simp [AsmCore.leBytes32]
  refine ⟨AtomSep.LinuxMem.writeBytes_keepsFrozen (hlen4.symm ▸ hcw4), rfl, rfl, rfl,
    AtomSep.LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
      (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
        AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (AsmCore.leBytes32 avail)),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : AtomSep.LinuxMemRel x86SyscallEnv.cfg m os
      (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) (AsmCore.leBytes32 avail).length •
        (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
          (AtomSep.LinuxMemFrag.fragFsTree dqFs tree • frame))) := by
    rw [hlen4]
    have heq1 : AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) 4 •
        (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc • (AtomSep.LinuxMemFrag.fragFsTree dqFs tree • frame)) =
      ((AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc • AtomSep.LinuxMemFrag.fragFsTree dqFs tree) •
        AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) 4) • frame := by ac_rfl
    exact heq1 ▸ hfr
  have heq2 : AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (AsmCore.leBytes32 avail) •
      (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc • (AtomSep.LinuxMemFrag.fragFsTree dqFs tree • frame)) =
    (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
      (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
        AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (AsmCore.leBytes32 avail))) • frame := by ac_rfl
  exact heq2 ▸ AtomSep.linuxMemRel_upd_uninit_writeBytes h1

theorem step_syscall_ioctl_fionread_uninit_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {fd : BitVec 64} {dqFd dqFs : DFrac} {desc : AsmCore.FdEntry}
    {tree : AsmCore.FsTree}
    (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false)
    (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile)
    (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIONREAD_W32) :
    let avail : BitVec 32 :=
      BitVec.ofNat 32 ((tree.inodes desc.ino).map (·.content.size) |>.getD 0) -
        BitVec.ofNat 32 desc.offset
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
        (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
          AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) 4)))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
            (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
              AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (AsmCore.leBytes32 avail))))))) := by
  intro avail
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn AsmCore.execIoctl) hnr (fun _ _ h => syscall_standard_ioctl h) ?_
  have hstep := linuxStep_ioctl_fionread_uninit (onExit := onExit) (dqFd := dqFd) (dqFs := dqFs)
    (tree := tree) hnonneg hfd hkind hcmd
  have hassoc : (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc • AtomSep.LinuxMemFrag.fragFsTree dqFs tree) •
      AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) 4 =
    AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
      (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
        AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) 4) := by ac_rfl
  rwa [hassoc] at hstep

theorem step_syscall_ioctl_fionread_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {fd : BitVec 64} {dqFd dqFs : DFrac} {desc : AsmCore.FdEntry}
    {tree : AsmCore.FsTree} {oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false)
    (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile)
    (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIONREAD_W32)
    (hlen : oldBs.length = 4) :
    let avail : BitVec 32 :=
      BitVec.ofNat 32 ((tree.inodes desc.ino).map (·.content.size) |>.getD 0) -
        BitVec.ofNat 32 desc.offset
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
        (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
          AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) oldBs)))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
            (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
              AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (AsmCore.leBytes32 avail))))))) := by
  intro avail
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn AsmCore.execIoctl) hnr (fun _ _ h => syscall_standard_ioctl h) ?_
  have hstep2 := AtomSep.linuxSyscallStep_ptsTo_of_uninit hlen
    (linuxStep_ioctl_fionread_uninit (onExit := onExit) (dqFd := dqFd) (dqFs := dqFs)
      (tree := tree) hnonneg hfd hkind hcmd)
  have hassoc : (AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc • AtomSep.LinuxMemFrag.fragFsTree dqFs tree) •
      AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) oldBs =
    AtomSep.LinuxMemFrag.fragFdOwn fd dqFd desc •
      (AtomSep.LinuxMemFrag.fragFsTree dqFs tree •
        AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) oldBs) := by ac_rfl
  rwa [hassoc] at hstep2

theorem step_syscall_poll_zero_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_poll)
    (hnfds0 : ((rb.regs.get .rsi).truncate 32).toNat = 0)
    (htimeout0 : (rb.regs.get .rdx).truncate 32 = 0#32)
    (hufds_va : (rb.regs.get .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    SyscallStepObligation onExit oom onFault pc rb (ofLinux {})
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗ ownFrag (ofLinux {})))) :=
  syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn X86.execPoll) hnr
    (fun _ _ h => syscall_standard_poll h)
    (AtomSep.LinuxSyscallStep.ofPureRet fun m os _ _ => by
      unfold X86.execPoll
      have hnmax : ¬ (0 > AsmCore.FsState.maxOpenFds) := by decide
      have hnotgt : ¬ ((rb.regs.get .rdi).toNat > X86_USER_VA_LIMIT.toNat) := by omega
      simp only [x86ArgsOfRegs, x86SyscallEnv, x86Abi, htimeout0, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hnfds0, hnmax, beq_self_eq_true, hnotgt])

theorem step_syscall_poll_stdio_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {ufdsBs rem : List (BitVec 8)} {dq1 dq2 : DFrac} {e1 e2 : AsmCore.FdEntry}
    (hnr : rb.regs.get .rax = __NR_poll)
    (hnfds_pos : 0 < ((rb.regs.get .rsi).truncate 32).toNat)
    (hnfds_max : ((rb.regs.get .rsi).truncate 32).toNat ≤ AsmCore.FsState.maxOpenFds)
    (htimeout0 : (rb.regs.get .rdx).truncate 32 = 0#32)
    (hufds_valid : AtomSep.ValidPpollStdioBuf ((rb.regs.get .rsi).truncate 32).toNat ufdsBs)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs •
        (AtomSep.LinuxMemFrag.fragStdin rem •
          (AtomSep.LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • AtomSep.LinuxMemFrag.fragFdOwn 2#64 dq2 e2))))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1)
            (AtomSep.ppollClearRevents ufdsBs) •
            (AtomSep.LinuxMemFrag.fragStdin rem •
              (AtomSep.LinuxMemFrag.fragFdOwn 1#64 dq1 e1 •
                AtomSep.LinuxMemFrag.fragFdOwn 2#64 dq2 e2))))))) := by
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn X86.execPoll) hnr
    (fun _ _ h => syscall_standard_poll h) ?_
  refine AtomSep.LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  let nfds := ((rb.regs.get .rsi).truncate 32).toNat
  obtain ⟨hallR, hcr, hcw, hrevW, hfr, hva'⟩ := AtomSep.ppoll_stdio_mem_ok hufds_valid.1 hva hrel
  have hufds_va : (rb.regs.get .rdi).toNat + nfds * 8 ≤ X86_USER_VA_LIMIT.toNat :=
    AtomSep.va_bound_of_canWriteCore x86VaSlotConfig.vaLimit_le hva (by omega)
      (by rw [← hufds_valid.1]; exact AtomSep.linuxMemRel_ptsTo_len_le (AtomSep.linuxMemRel_mono_left hrel)) hcw
  have hufds_nowrap : (rb.regs.get .rdi).toNat + nfds * 8 ≤ 2 ^ 64 := by
    have := x86VaSlotConfig.vaLimit_le; omega
  have heval := AtomSep.evalPpollEntries_stdio_core hufds_nowrap hufds_valid he1 he2 hrel
  have hres : X86.execPoll x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
      AsmCore.SyscallResult.retVal (m.writeBytes (rb.regs.get .rdi) (AtomSep.ppollClearRevents ufdsBs)) os 0#64 := by
    unfold X86.execPoll
    dsimp only
    have hnmax : ¬ (nfds > AsmCore.FsState.maxOpenFds) := by dsimp only [nfds]; omega
    have hnfds0 : (nfds == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := eq_of_beq h; dsimp only [nfds] at this; omega
    dsimp only [nfds] at hufds_nowrap hnmax hnfds0 hallR hcr hrevW heval
    simp only [x86ArgsOfRegs, htimeout0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hnmax, hnfds0, hufds_nowrap, decide_true, Bool.not_true, hallR, Bool.or_self, hcr,
      heval, hrevW]
  rw [hres]
  exact ⟨hfr, rfl, rfl, rfl, hva', hsig, _, fun _ hframe => AtomSep.linuxMemRel_ppoll_stdio_upd hframe, rfl, rfl⟩

/-- `poll(ufds, nfds, 0)` on stdio descriptors using `fragStdout`/`fragStderr` directly (zero `fdOwn` needed). -/
theorem step_syscall_poll_stdio_streams_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {ufdsBs rem outBs errBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_poll)
    (hnfds_pos : 0 < ((rb.regs.get .rsi).truncate 32).toNat)
    (hnfds_max : ((rb.regs.get .rsi).truncate 32).toNat ≤ AsmCore.FsState.maxOpenFds)
    (htimeout0 : (rb.regs.get .rdx).truncate 32 = 0#32)
    (hufds_valid : AtomSep.ValidPpollStdioBuf ((rb.regs.get .rsi).truncate 32).toNat ufdsBs) :
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs •
        (AtomSep.LinuxMemFrag.fragStdin rem •
          (AtomSep.LinuxMemFrag.fragStdout outBs • AtomSep.LinuxMemFrag.fragStderr errBs))))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb 0#64 ∗
          ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1)
            (AtomSep.ppollClearRevents ufdsBs) •
            (AtomSep.LinuxMemFrag.fragStdin rem •
              (AtomSep.LinuxMemFrag.fragStdout outBs • AtomSep.LinuxMemFrag.fragStderr errBs))))))) := by
  refine syscallStepObligation_of_linuxSyscallStep_eq
    (h := AsmCore.SyscallHandlerRel.ofFn X86.execPoll) hnr
    (fun _ _ h => syscall_standard_poll h) ?_
  refine AtomSep.LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  let nfds := ((rb.regs.get .rsi).truncate 32).toNat
  obtain ⟨hallR, hcr, hcw, hrevW, hfr, hva'⟩ := AtomSep.ppoll_stdio_mem_ok hufds_valid.1 hva hrel
  have hufds_va : (rb.regs.get .rdi).toNat + nfds * 8 ≤ X86_USER_VA_LIMIT.toNat :=
    AtomSep.va_bound_of_canWriteCore x86VaSlotConfig.vaLimit_le hva (by omega)
      (by rw [← hufds_valid.1]; exact AtomSep.linuxMemRel_ptsTo_len_le (AtomSep.linuxMemRel_mono_left hrel)) hcw
  have hufds_nowrap : (rb.regs.get .rdi).toNat + nfds * 8 ≤ 2 ^ 64 := by
    have := x86VaSlotConfig.vaLimit_le; omega
  have hbuf := AtomSep.linuxMemRel_mono_left hrel
  have hrest := AtomSep.linuxMemRel_mono_right hrel
  have hstdin := AtomSep.linuxMemRel_mono_left hrest
  obtain ⟨d1, hfd1, hk1, _⟩ := AtomSep.linuxMemRel_stdout_fd1 (AtomSep.linuxMemRel_mono_left (AtomSep.linuxMemRel_mono_right hrest))
  obtain ⟨d2, hfd2, hk2, _⟩ := AtomSep.linuxMemRel_stderr_fd2 (AtomSep.linuxMemRel_mono_right (AtomSep.linuxMemRel_mono_right hrest))
  have hrelFd : AtomSep.LinuxMemRel x86VaSlotConfig m os
      (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs •
        (AtomSep.LinuxMemFrag.fragStdin rem •
          (AtomSep.LinuxMemFrag.fragFdOwn 1#64 (.own 1) d1 •
            AtomSep.LinuxMemFrag.fragFdOwn 2#64 (.own 1) d2))) := by
    refine ⟨?_, ?_, ?_, trivial, Nat.zero_le _, ?_, Nat.zero_le _, ?_, trivial, trivial,
      trivial, ?_, trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
    · intro a c hc
      have hdm : (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs).dataMem a = some c := by
        cases h : (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs).dataMem a with
        | none =>
          have hc' : (none : Option _) = some c := by
            have := hc
            change ((AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs).dataMem a ⊙
              (none ⊙ (none ⊙ none))) = some c at this
            rw [h] at this; exact this
          exact nomatch hc'
        | some v =>
          have hc' : some v = some c := by
            have := hc
            change ((AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdi) (.own 1) ufdsBs).dataMem a ⊙
              (none ⊙ (none ⊙ none))) = some c at this
            rw [h] at this; exact this
          exact hc'
      exact hbuf.1 a c hdm
    · intro a ag hag; exact nomatch hag
    · intro a ag hag; exact nomatch hag
    · refine ⟨fun _ => AtomSep.linuxMemRel_fsOfdInv_of_stdin hstdin, fun fd x hx => ?_⟩
      by_cases h1 : fd = 1#64
      · subst h1
        have hfx : x = (Iris.DFrac.own 1, Iris.toAgree ⟨d1⟩) := (Option.some.inj hx).symm
        rw [hfx]; exact ⟨by decide, rfl, d1, rfl, AtomSep.fdsEntryRel_of_eq hfd1⟩
      · by_cases h2 : fd = 2#64
        · subst h2
          have hfx : x = (Iris.DFrac.own 1, Iris.toAgree ⟨d2⟩) := (Option.some.inj hx).symm
          rw [hfx]; exact ⟨by decide, rfl, d2, rfl, AtomSep.fdsEntryRel_of_eq hfd2⟩
        · have h1b : (fd == 1#64) = false := beq_false_of_ne h1
          have h2b : (fd == 2#64) = false := beq_false_of_ne h2
          have hx' : ((none : Option (Iris.DFrac × Iris.Agree (AtomSep.DiscreteVal AsmCore.FdEntry))) ⊙
            (none ⊙
            ((if (fd == 1#64) = true then some (Iris.DFrac.own 1, Iris.toAgree ⟨d1⟩) else none) ⊙
             (if (fd == 2#64) = true then some (Iris.DFrac.own 1, Iris.toAgree ⟨d2⟩) else none)))) = some x := hx
          simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hx'
          exact nomatch hx'
    · exact hstdin.2.2.2.2.2.2.2.1
    · exact hbuf.2.2.2.2.2.2.2.2.2.2.2.1
  have heval := AtomSep.evalPpollEntries_stdio_core hufds_nowrap hufds_valid (Or.inl hk1) (Or.inl hk2) hrelFd
  have hres : X86.execPoll x86SyscallEnv.abi (x86ArgsOfRegs rb) m os =
      AsmCore.SyscallResult.retVal (m.writeBytes (rb.regs.get .rdi) (AtomSep.ppollClearRevents ufdsBs)) os 0#64 := by
    unfold X86.execPoll; dsimp only
    have hnmax : ¬ (nfds > AsmCore.FsState.maxOpenFds) := by dsimp only [nfds]; omega
    have hnfds0 : (nfds == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := eq_of_beq h; dsimp only [nfds] at this; omega
    dsimp only [nfds] at hufds_nowrap hnmax hnfds0 hallR hcr hrevW heval
    simp only [x86ArgsOfRegs, htimeout0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hnmax, hnfds0, hufds_nowrap, decide_true, Bool.not_true, hallR, Bool.or_self, hcr,
      heval, hrevW]
  rw [hres]
  exact ⟨hfr, rfl, rfl, rfl, hva', hsig, _, fun _ hframe => AtomSep.linuxMemRel_ppoll_stdio_upd hframe, rfl, rfl⟩

private theorem length_encodeSchedAffinityMask (nrCpuIds : Nat) (words : List (BitVec 64))
    (numWords : Nat) :
    (AsmCore.encodeSchedAffinityMask nrCpuIds words numWords).length = numWords * 8 := by
  unfold AsmCore.encodeSchedAffinityMask
  have hflat : ∀ l : List (BitVec 64), (l.flatMap AsmCore.leBytes64).length = l.length * 8 := by
    intro l; induction l with
    | nil => rfl
    | cons w ws ih => simp [List.flatMap_cons, AsmCore.leBytes64, ih]; omega
  dsimp only
  rw [hflat]
  split
  · cases h : (List.range numWords).map _ with
    | nil =>
      have hlen : ((List.range numWords).map (fun i =>
        let rem := nrCpuIds - i * 64
        let mask64 : BitVec 64 :=
          if rem == 0 then 0#64
          else if rem ≥ 64 then BitVec.allOnes 64
          else (1#64 <<< rem) - 1#64
        (words.getD i 0#64) &&& mask64)).length = numWords := by simp
      rw [h] at hlen; simp at hlen ⊢; omega
    | cons w0 ws =>
      have hlen : ((List.range numWords).map (fun i =>
        let rem := nrCpuIds - i * 64
        let mask64 : BitVec 64 :=
          if rem == 0 then 0#64
          else if rem ≥ 64 then BitVec.allOnes 64
          else (1#64 <<< rem) - 1#64
        (words.getD i 0#64) &&& mask64)).length = numWords := by simp
      rw [h] at hlen; simp at hlen ⊢; omega
  · simp

theorem step_syscall_sched_getaffinity_invalid_len_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_sched_getaffinity)
    (hinv : ((rb.regs.get .rsi).truncate 32 * 8#32) = 0#32 ∨
            ((rb.regs.get .rsi).truncate 32 &&& 7#32) ≠ 0#32) :
    SyscallStepObligation onExit oom onFault pc rb (ofLinux {})
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        (ownFragAfterSyscall rb (-AsmCore.EINVAL) ∗
          ownFrag (ofLinux {})))) := by
  refine syscallStepObligation_of_linuxSyscallStep_eq hnr
    (fun _ _ h => syscall_standard_sched_getaffinity h) ?_
  intro m os hva hsig _
  have hcond : (((rb.regs.get .rsi).truncate 32 * 8#32 == 0#32) ||
      ((rb.regs.get .rsi).truncate 32 &&& 7#32 != 0#32)) = true := by
    rcases hinv with h | h
    · simp [h]
    · simp [bne_iff_ne.mpr h]
  have hiff : ∀ P : AsmCore.SyscallResult → Prop,
      AsmCore.execSchedGetaffinityRel x86SyscallEnv.abi (x86ArgsOfRegs rb) m os P ↔
        P (AsmCore.SyscallResult.retVal m os (-AsmCore.EINVAL)) := fun P => by
    unfold AsmCore.execSchedGetaffinityRel
    simp only [x86ArgsOfRegs, hcond, ↓reduceIte]
  refine ⟨⟨AsmCore.SyscallResult.retVal m os (-AsmCore.EINVAL), fun P hP => (hiff P).mpr hP⟩,
    fun P hP => ⟨AsmCore.SyscallResult.retVal m os (-AsmCore.EINVAL), (hiff P).mp hP,
      AtomSep.keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, {}, fun _ h => h, rfl, rfl⟩)⟩⟩

private theorem linuxStep_sched_getaffinity_core
    {args : AsmCore.SyscallArgs} {fPre : AtomSep.LinuxMemFrag}
    {fPostOf : Nat → List (BitVec 8) → AtomSep.LinuxMemFrag}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {onOom : X86.Memory → AsmCore.LinuxOsState → Prop}
    (hpid : args.a0.truncate 32 = 0#32 ∨ args.a0.truncate 32 = 1#32)
    (hlen_mul : args.a1.truncate 32 * 8#32 ≠ 0#32)
    (hlen_align : (args.a1.truncate 32 &&& 7#32) = 0#32)
    (hcwOf : ∀ m os, AtomSep.LinuxMemRel x86SyscallEnv.cfg m os fPre →
      m.canWrite args.a2 (args.a1.truncate 32).toNat = true)
    (hupdOf : ∀ m os retlen (outBytes : List (BitVec 8)),
      retlen ≤ (args.a1.truncate 32).toNat → outBytes.length = retlen →
      ∀ frame, AtomSep.LinuxMemRel x86SyscallEnv.cfg m os (fPre • frame) →
        AtomSep.LinuxMemRel x86SyscallEnv.cfg (m.writeBytes args.a2 outBytes) os
          (fPostOf retlen outBytes • frame)) :
    let len := (args.a1.truncate 32).toNat
    AtomSep.LinuxSyscallStep x86SyscallEnv AsmCore.execSchedGetaffinityRel args fPre onExit onOom
      (fun ret f =>
        ((ret = -AsmCore.EINVAL ∨ ret = -AsmCore.ENOMEM ∨ ret = -AsmCore.EPERM) ∧ f = fPre) ∨
        (∃ retlen : Nat, ∃ outBytes : List (BitVec 8),
          8 ≤ retlen ∧ retlen ≤ len ∧ retlen ≤ 1024 ∧ retlen % 8 = 0 ∧
          outBytes.length = retlen ∧ ret = BitVec.ofNat 64 retlen ∧ f = fPostOf retlen outBytes)) := by
  intro len m os hva hsig hrel
  have hlen_pos : 0 < len := Classical.byContradiction fun h0 => by
    have hz : args.a1.truncate 32 = 0#32 := BitVec.eq_of_toNat_eq (by
      dsimp only [len] at h0; simp only [BitVec.toNat_ofNat]; omega)
    exact hlen_mul (by rw [hz]; decide)
  have hlen_mod8 : len % 8 = 0 := by
    have h := congrArg BitVec.toNat hlen_align
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h
    dsimp only [len]; rw [(Nat.and_two_pow_sub_one_eq_mod _ 3).symm]; exact h
  have hlen64 : len ≤ 2 ^ 64 := by dsimp only [len]; have := (args.a1.truncate 32).isLt; omega
  have hcwFull : m.canWrite args.a2 len = true := hcwOf m os hrel
  have hvaFull : args.a2.toNat + len ≤ X86_USER_VA_LIMIT.toNat :=
    AtomSep.va_bound_of_canWriteCore x86VaSlotConfig.vaLimit_le hva hlen_pos hlen64 hcwFull
  have hcond_f : ((args.a1.truncate 32 * 8#32 == 0#32) || (args.a1.truncate 32 &&& 7#32 != 0#32)) = false := by
    simp [beq_eq_false_iff_ne.mpr hlen_mul, hlen_align]
  have hpid_slt : (args.a0.truncate 32).slt 0#32 = false := by rcases hpid with hp | hp <;> (rw [hp]; decide)
  have hpid_ok : (args.a0.truncate 32 != 0#32 && args.a0.truncate 32 != 1#32) = false := by
    rcases hpid with hp | hp <;> (rw [hp]; decide)
  constructor
  · refine ⟨AsmCore.SyscallResult.retVal m os (-AsmCore.ENOMEM), fun P hP => ?_⟩
    unfold AsmCore.execSchedGetaffinityRel
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨1, Nat.le_refl _, by decide, ?_⟩
    have h8 : 8 ≤ (args.a1.truncate 32 * 8#32).toNat := by
      have hne0 : (args.a1.truncate 32 * 8#32).toNat ≠ 0 := fun h => hlen_mul (BitVec.eq_of_toNat_eq h)
      have hmul : (args.a1.truncate 32 * 8#32).toNat % 8 = 0 := by
        rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
      omega
    simp only [show ¬ (args.a1.truncate 32 * 8#32).toNat < 1 by omega, ↓reduceIte]
    exact Or.inl hP
  · intro P hP
    unfold AsmCore.execSchedGetaffinityRel at hP
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hP
    obtain ⟨nrCpuIds, hnr1, hnrMax, hbranch⟩ := hP
    split at hbranch
    · exact ⟨_, hbranch, AtomSep.keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, Or.inl ⟨Or.inl rfl, rfl⟩⟩)⟩
    · rcases hbranch with hEnomem | hPidBranch
      · exact ⟨_, hEnomem, AtomSep.keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩⟩)⟩
      · simp only [hpid_slt, hpid_ok, Bool.false_eq_true, ↓reduceIte] at hPidBranch
        rcases hPidBranch with hEperm | hCopy
        · exact ⟨_, hEperm, AtomSep.keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩⟩)⟩
        · let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
          let retlen := min len cpumaskSize
          have hret_le_len : retlen ≤ len := Nat.min_le_left _ _
          have hret_ge8 : 8 ≤ retlen := Nat.le_min.mpr ⟨by omega, by dsimp only [cpumaskSize]; omega⟩
          have hret_le1024 : retlen ≤ 1024 := Nat.le_trans (Nat.min_le_right _ _) (by dsimp only [cpumaskSize]; omega)
          have hret_mod8 : retlen % 8 = 0 := by
            dsimp only [retlen]; by_cases hle : len ≤ cpumaskSize
            · rw [Nat.min_eq_left hle]; exact hlen_mod8
            · rw [Nat.min_eq_right (by omega)]; dsimp only [cpumaskSize]; omega
          have hcwRet : m.canWrite args.a2 retlen = true := canWrite_prefix_local hret_le_len hcwFull
          have hvaRet : args.a2.toNat + retlen ≤ x86SyscallEnv.abi.userVaLimit.toNat := by
            change args.a2.toNat + retlen ≤ X86_USER_VA_LIMIT.toNat; omega
          change (if !decide (args.a2.toNat + retlen ≤ x86SyscallEnv.abi.userVaLimit.toNat) ||
              !m.canWrite args.a2 retlen then _ else _) at hCopy
          simp only [hvaRet, hcwRet, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hCopy
          obtain ⟨words, hOut⟩ := hCopy
          let outBytes := AsmCore.encodeSchedAffinityMask nrCpuIds words (retlen / 8)
          have houtLen : outBytes.length = retlen := by
            dsimp only [outBytes]; rw [length_encodeSchedAffinityMask]; omega
          exact ⟨_, hOut, AtomSep.LinuxMem.writeBytes_keepsFrozen (houtLen.symm ▸ hcwRet),
            Or.inr (Or.inr ⟨rfl, rfl, rfl, AtomSep.LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
              fPostOf retlen outBytes, fun frame hfr => hupdOf m os retlen outBytes hret_le_len houtLen frame hfr,
              Or.inr ⟨retlen, outBytes, hret_ge8, hret_le_len, hret_le1024, hret_mod8, houtLen, rfl, rfl⟩⟩)⟩

theorem step_syscall_sched_getaffinity_uninit_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    (hnr : rb.regs.get .rax = __NR_sched_getaffinity)
    (hpid : (rb.regs.get .rdi).truncate 32 = 0#32 ∨ (rb.regs.get .rdi).truncate 32 = 1#32)
    (hlen_mul : (rb.regs.get .rsi).truncate 32 * 8#32 ≠ 0#32)
    (hlen_align : ((rb.regs.get .rsi).truncate 32 &&& 7#32) = 0#32) :
    let len := ((rb.regs.get .rsi).truncate 32).toNat
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) len))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        ((∃ errRet : BitVec 64,
            ⌜errRet = -AsmCore.EINVAL ∨ errRet = -AsmCore.ENOMEM ∨ errRet = -AsmCore.EPERM⌝ ∗
            (ownFragAfterSyscall rb errRet ∗
              ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) len)))) ∨
         (∃ retlen : Nat, ∃ outBytes : List (BitVec 8),
            ⌜8 ≤ retlen ∧ retlen ≤ len ∧ retlen ≤ 1024 ∧ retlen % 8 = 0 ∧ outBytes.length = retlen⌝ ∗
            (ownFragAfterSyscall rb (BitVec.ofNat 64 retlen) ∗
              ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) outBytes ⊙
                AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen)
                  (len - retlen)))))))) := by
  intro len
  refine syscallStepObligation_of_linuxSyscallStep hnr
    (fun _ _ h => syscall_standard_sched_getaffinity h)
    (linuxStep_sched_getaffinity_core (fPre := AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) len)
      (fPostOf := fun retlen outBytes => AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) outBytes ⊙
        AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen))
      hpid hlen_mul hlen_align (fun _ _ hrel => (AtomSep.linuxMemRel_ptsToUninit_canWrite hrel).2)
      fun m os retlen outBytes hret_le houtLen frame hfr => by
        change retlen ≤ len at hret_le
        have hlen64 : len ≤ 2 ^ 64 := by dsimp only [len]; have := ((rb.regs.get .rsi).truncate 32).isLt; omega
        have hsplit := AtomSep.LinuxMemFrag.fragPtsToUninit_add (rb.regs.get .rdx) (n1 := retlen) (n2 := len - retlen) (by omega)
        rw [Nat.add_sub_of_le hret_le] at hsplit
        change AtomSep.LinuxMemRel x86SyscallEnv.cfg m os (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) len • frame) at hfr
        rw [hsplit] at hfr
        have h1 : AtomSep.LinuxMemRel x86SyscallEnv.cfg m os
            (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) outBytes.length •
              (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen) • frame)) := by
          rw [houtLen]
          have heq1 : (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) retlen ⊙
              AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen)) ⊙ frame =
            AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx) retlen •
              (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen) • frame) := by ac_rfl
          exact heq1 ▸ hfr
        have heq2 : AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) outBytes •
            (AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen) • frame) =
          (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) outBytes ⊙
            AtomSep.LinuxMemFrag.fragPtsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen)) ⊙ frame := by ac_rfl
        exact heq2 ▸ AtomSep.linuxMemRel_upd_uninit_writeBytes h1) ?_
  rintro ret fPost (⟨herr, rfl⟩ | ⟨retlen, outBytes, h8, hle, h1024, hmod, hout, rfl, rfl⟩)
  · exact pure_sep_intro_l rfl (bi_or_l_of (bi_exists_intro_pure ret herr .rfl))
  · exact pure_sep_intro_l rfl (bi_or_r_of (bi_exists_intro_of retlen (bi_exists_intro_pure outBytes ⟨h8, hle, h1024, hmod, hout⟩ .rfl)))

theorem step_syscall_sched_getaffinity_raw
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
    {oldBytes : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_sched_getaffinity)
    (hpid : (rb.regs.get .rdi).truncate 32 = 0#32 ∨ (rb.regs.get .rdi).truncate 32 = 1#32)
    (hlen_mul : (rb.regs.get .rsi).truncate 32 * 8#32 ≠ 0#32)
    (hlen_align : ((rb.regs.get .rsi).truncate 32 &&& 7#32) = 0#32)
    (hlen : oldBytes.length = ((rb.regs.get .rsi).truncate 32).toNat) :
    let len := ((rb.regs.get .rsi).truncate 32).toNat
    SyscallStepObligation onExit oom onFault pc rb
      (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) oldBytes))
      (fun pc' => iprop(⌜pc' = pc + 2#64⌝ ∗
        ((∃ errRet : BitVec 64,
            ⌜errRet = -AsmCore.EINVAL ∨ errRet = -AsmCore.ENOMEM ∨ errRet = -AsmCore.EPERM⌝ ∗
            (ownFragAfterSyscall rb errRet ∗
              ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) oldBytes)))) ∨
         (∃ retlen : Nat, ∃ outBytes : List (BitVec 8),
            ⌜8 ≤ retlen ∧ retlen ≤ len ∧ retlen ≤ 1024 ∧ retlen % 8 = 0 ∧ outBytes.length = retlen⌝ ∗
            (ownFragAfterSyscall rb (BitVec.ofNat 64 retlen) ∗
              ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1)
                (outBytes ++ oldBytes.drop retlen)))))))) := by
  intro len
  refine syscallStepObligation_of_linuxSyscallStep hnr
    (fun _ _ h => syscall_standard_sched_getaffinity h)
    (linuxStep_sched_getaffinity_core (fPre := AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) oldBytes)
      (fPostOf := fun retlen outBytes => AtomSep.LinuxMemFrag.fragPtsTo (rb.regs.get .rdx) (.own 1) (outBytes ++ oldBytes.drop retlen))
      hpid hlen_mul hlen_align (fun m _ hrel => by change m.canWrite (rb.regs.get .rdx) len = true; dsimp only [len]; rw [← hlen]; exact (AtomSep.linuxMemRel_ptsTo_canWrite_full hrel).2)
      fun m os retlen outBytes hret_le houtLen frame hfr => by
        change retlen ≤ len at hret_le
        have hlen64 : len ≤ 2 ^ 64 := by dsimp only [len]; have := ((rb.regs.get .rsi).truncate 32).isLt; omega
        have htakeLen : (oldBytes.take retlen).length = outBytes.length := by rw [List.length_take_of_le (by omega), houtLen]
        have hsplitOld := linuxFragPtsTo_append (addr := rb.regs.get .rdx) (dq := .own 1)
          (bs1 := oldBytes.take retlen) (bs2 := oldBytes.drop retlen) (by rw [← List.length_append, List.take_append_drop]; omega)
        rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsplitOld
        have hmergeNew := linuxFragPtsTo_append (addr := rb.regs.get .rdx) (dq := .own 1)
          (bs1 := outBytes) (bs2 := oldBytes.drop retlen) (by rw [List.length_drop]; omega)
        rw [houtLen] at hmergeNew
        rw [hsplitOld] at hfr; rw [hmergeNew]
        have h2 := AtomSep.linuxMemRel_upd_ptsTo_writeBytes htakeLen (by rwa [ORA.assoc] : AtomSep.LinuxMemRel x86SyscallEnv.cfg m os _)
        rwa [← ORA.assoc]) ?_
  rintro ret fPost (⟨herr, rfl⟩ | ⟨retlen, outBytes, h8, hle, h1024, hmod, hout, rfl, rfl⟩)
  · exact pure_sep_intro_l rfl (bi_or_l_of (bi_exists_intro_pure ret herr .rfl))
  · exact pure_sep_intro_l rfl (bi_or_r_of (bi_exists_intro_of retlen (bi_exists_intro_pure outBytes ⟨h8, hle, h1024, hmod, hout⟩ .rfl)))

end X86.Model
