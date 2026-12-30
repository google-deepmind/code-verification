/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Drivers.Random
public import AsmCore.Syscalls.Kernel.Time
public import AsmCore.Syscalls.Fs.Fcntl
public import AsmCore.Syscalls.Fs.Stat
public import AsmCore.Syscalls.Fs.ReadWrite
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallFsDefsCore
import ProofLib.Core.LinuxMemHelpers

/-!
# Architecture-Neutral Non-Deterministic, `fcntl`, `fstat`, & `lseek` Syscall Soundness (`ProofLib.Core.ModelOracleSyscallsCore`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Proves `LinuxSyscallStep` transition soundness over `LinuxMemFrag` and `LinuxMemRel`
  for non-deterministic syscalls (`execGetrandomRel`, `execClockGettimeRel`) and
  descriptor-control / metadata / seek syscalls (`execFcntl`, `execFstat`, `execLseek`).
  Lifted onto architectural register banks once by each ISA.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. Shared Pure & `LinuxMemRel` Helpers -/

private theorem slt_zero32_false_of_zeroExtend64 {w : BitVec 32} {fd : BitVec 64}
    (hfd : w.zeroExtend 64 = fd) (hlt : fd.toNat < 2 ^ 31) :
    w.slt 0#32 = false := by
  have hw_lt : w.toNat < 2 ^ 31 := by
    have heq : (w.zeroExtend 64).toNat = fd.toNat := congrArg BitVec.toNat hfd
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64)] at heq
    omega
  rw [BitVec.slt_eq_decide]
  have hw_int : w.toInt = (w.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * w.toNat < 2 ^ 32 by omega]
  have h0_int : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [hw_int, h0_int]; exact decide_eq_false (by omega)

private theorem linuxMemRel_ptsTo_to_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {oldBs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs • frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr oldBs.length • frame) := by
  have hpre := linuxMemRel_mono_left hrel
  have hlen64 : oldBs.length ≤ 2 ^ 64 := linuxMemRel_ptsTo_len_le hpre
  refine linuxMemRel_of_mem_same_perm (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl m)
    (by simp [LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragPtsTo])
    (by simp [LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragPtsTo]) ?_ hrel
  intro a c hc
  by_cases hIdx : (a - addr).toNat < oldBs.length
  · have hfrNone : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = _
          rw [hfa]; simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]; rfl)
        rcases cf with _ | ⟨dq2, _⟩ | _ <;>
          first
          | exact False.elim hbad
          | exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hbad.1.validN)
    have hnew : (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a =
        some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnew, hfrNone] at hc; injection hc with hcEq; subst hcEq
    obtain ⟨_, _, _, hnlf, _, hperm⟩ :=
      hpre.1 a (.inr (.own 1, Iris.toAgree ⟨oldBs[(a - addr).toNat]'hIdx⟩)) (by
        simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte])
    exact ⟨hperm, hnlf⟩
  · have hnewNone : (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]
    have holdNone : (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnewNone] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = some c
      rw [holdNone]; exact hc)

private theorem linuxSyscallStep_weaken_pre {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fPre1 fPre2 : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hweaken : ∀ m os frame,
      LinuxMemRel env.cfg m os (fPre2 • frame) → LinuxMemRel env.cfg m os (fPre1 • frame))
    (hs : LinuxSyscallStep env h args fPre1 onExit onOom post) :
    LinuxSyscallStep env h args fPre2 onExit onOom post := by
  intro m os hva hsig hrel2
  have hrel1 : LinuxMemRel env.cfg m os fPre1 := by
    have h1 := hweaken m os {} (by simpa [Iris.ORA.unit_right_id_L] using hrel2)
    simpa [Iris.ORA.unit_right_id_L] using h1
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel1
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with hExit | hOom | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl hExit
  · exact Or.inr (Or.inl hOom)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost,
      fun frame hfr => hupd frame (hweaken m os frame hfr), hp⟩)

private theorem linuxSyscallStep_ptsTo_of_uninit {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {addr : BitVec 64} {oldBytes : List (BitVec 8)} {len : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hlen : oldBytes.length = len)
    (hs : LinuxSyscallStep env h args (LinuxMemFrag.fragPtsToUninit addr len) onExit onOom post) :
    LinuxSyscallStep env h args (LinuxMemFrag.fragPtsTo addr (.own 1) oldBytes) onExit onOom post := by
  subst hlen
  exact linuxSyscallStep_weaken_pre (fun _ _ _ hfr => linuxMemRel_ptsTo_to_uninit hfr) hs

private theorem fs_lookupFd_eq_ok_of_fds {fs : FsState} {rawFd : BitVec 32} {fd : BitVec 64}
    {desc : FdEntry} (hfd : rawFd.zeroExtend 64 = fd) (hslt : rawFd.slt 0#32 = false)
    (hfds : fs.fds fd = some desc) :
    fs.lookupFd rawFd = .ok (fd, desc) := by
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt (hfd ▸ hfds)
  simp only [FsState.lookupFd, hlu, hfd, hof]

private theorem fs_lookupFdSlot_neg {fs : FsState} {rawFd : BitVec 32}
    (hneg : rawFd.slt 0#32 = true) :
    fs.lookupFdSlot rawFd = .errno 9#64 := by
  simp [FsState.lookupFdSlot, hneg]

private theorem fs_lookupFd_neg {fs : FsState} {rawFd : BitVec 32}
    (hneg : rawFd.slt 0#32 = true) :
    fs.lookupFd rawFd = .errno 9#64 := by
  simp [FsState.lookupFd, FsState.lookupFdSlot, hneg]

private theorem linuxStep_upd_fdOwn {env : LinuxSyscallEnv} {h : SyscallHandler}
    {args : SyscallArgs} {fd : BitVec 64} {desc desc' : FdEntry} {ret : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hne_stdio : desc.kind ≠ .stdio)
    (hdet : ∀ (m : Memory) (os : LinuxOsState),
      os.fs.fds fd = some desc →
      h env.abi args m os = SyscallResult.retVal m (os.setFs (os.fs.setFd fd (some desc'))) ret)
    (hkind : desc'.kind = desc.kind := by rfl)
    (hacc : desc'.accMode = desc.accMode := by rfl) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun r f => r = ret ∧ f = LinuxMemFrag.fragFdOwn fd (.own 1) desc') := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio hne_stdio hrel
  rw [hdet m os hsfd]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) desc',
    fun _ hfr => linuxMemRel_upd_fd hfr hkind hacc (fun h => hne_stdio h.1), rfl, rfl⟩

/-! ## 2. `getrandom` (`AsmCore.execGetrandomRel`) -/

/-- `getrandom` with `0 < args.a1.toNat ≤ MAX_RW_COUNT` into uninitialized
    `fragPtsToUninit args.a0 args.a1.toNat`, non-deterministically writing `args.a1.toNat` bytes
    and returning `args.a1`. -/
theorem linuxStep_getrandom_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags_mask : args.a2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : args.a1.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < args.a1.toNat := by omega) :
    LinuxSyscallStep env execGetrandomRel args
      (LinuxMemFrag.fragPtsToUninit args.a0 args.a1.toNat) onExit onOom
      (fun ret f =>
        ret = args.a1 ∧
        ∃ bytes : List (BitVec 8), bytes.length = args.a1.toNat ∧
          f = LinuxMemFrag.fragPtsTo args.a0 (.own 1) bytes) := by
  intro m os hva hsig hrel
  obtain ⟨_, hcw⟩ := linuxMemRel_ptsToUninit_canWrite hrel
  have hexcl_beq :
      ((args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
        (GRND_RANDOM ||| GRND_INSECURE)) = false := beq_eq_false_iff_ne.mpr hflags_excl
  have hcnt_gt : ¬ (args.a1.toNat > MAX_RW_COUNT) := by omega
  have hcnt0 : (args.a1 == 0#64) = false :=
    beq_eq_false_iff_ne.mpr fun h => by rw [h] at hpos; simp at hpos
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execGetrandomRel env.abi args m os P ↔
        ∃ bytes : List (BitVec 8), bytes.length = args.a1.toNat ∧
          P (SyscallResult.retVal (m.writeBytes args.a0 bytes) os args.a1) := fun P => by
    unfold execGetrandomRel
    simp only [hflags_mask, bne_self_eq_false, hexcl_beq, Bool.false_or, hcnt_gt, hcnt0,
      Bool.false_eq_true, ↓reduceIte, hcw, Bool.not_true]
  refine ⟨⟨SyscallResult.retVal (m.writeBytes args.a0 (List.replicate args.a1.toNat 0#8)) os args.a1,
      fun P hP => (hstep_iff P).mpr ⟨List.replicate args.a1.toNat 0#8, List.length_replicate, hP⟩⟩,
    fun P hP => ?_⟩
  obtain ⟨bytes, hlen, hPr⟩ := (hstep_iff P).mp hP
  refine ⟨SyscallResult.retVal (m.writeBytes args.a0 bytes) os args.a1, hPr,
    LinuxMem.writeBytes_keepsFrozen (hlen.symm ▸ hcw),
    Or.inr (Or.inr ⟨rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva args.a0 bytes, hsig,
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bytes,
      fun frame hfr => linuxMemRel_upd_uninit_writeBytes (hlen.symm ▸ hfr),
      rfl, bytes, hlen, rfl⟩)⟩

/-- `getrandom` with `0 < args.a1.toNat ≤ MAX_RW_COUNT` overwriting initialized
    `fragPtsTo args.a0 (.own 1) oldBytes`. -/
theorem linuxStep_getrandom {env : LinuxSyscallEnv} {args : SyscallArgs}
    {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags_mask : args.a2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : args.a1.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBytes.length = args.a1.toNat)
    (hpos : 0 < args.a1.toNat := by omega) :
    LinuxSyscallStep env execGetrandomRel args
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) oldBytes) onExit onOom
      (fun ret f =>
        ret = args.a1 ∧
        ∃ bytes : List (BitVec 8), bytes.length = args.a1.toNat ∧
          f = LinuxMemFrag.fragPtsTo args.a0 (.own 1) bytes) :=
  linuxSyscallStep_ptsTo_of_uninit hlen
    (linuxStep_getrandom_uninit hflags_mask hflags_excl hcount hpos)

/-- `getrandom` with `count = 0` (`args.a1 = 0#64`) and `args.a0.toNat ≤ env.cfg.vaLimit`,
    returning `0#64` without touching memory. -/
theorem linuxStep_getrandom_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags_mask : args.a2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount0 : args.a1 = 0#64)
    (hva : args.a0.toNat ≤ env.cfg.vaLimit := by omega) :
    LinuxSyscallStep env execGetrandomRel args {} onExit onOom
      (fun ret f => ret = 0#64 ∧ f = {}) := by
  intro m os hva_m hsig _
  have hexcl_beq :
      ((args.a2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) ==
        (GRND_RANDOM ||| GRND_INSECURE)) = false := beq_eq_false_iff_ne.mpr hflags_excl
  have hcnt_gt : ¬ ((0#64 : BitVec 64).toNat > MAX_RW_COUNT) := by decide
  have hva' : args.a0.toNat ≤ env.abi.userVaLimit.toNat := by rw [env.vaLimit_eq]; exact hva
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execGetrandomRel env.abi args m os P ↔ P (SyscallResult.retVal m os 0#64) := fun P => by
    unfold execGetrandomRel
    simp only [hcount0, hflags_mask, bne_self_eq_false, hexcl_beq, Bool.false_or, hcnt_gt,
      beq_self_eq_true, hva', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨SyscallResult.retVal m os 0#64, fun P hP => (hstep_iff P).mpr hP⟩, fun P hP => ?_⟩
  exact ⟨SyscallResult.retVal m os 0#64, (hstep_iff P).mp hP, keepsFrozen_refl m,
    Or.inr (Or.inr ⟨rfl, rfl, rfl, hva_m, hsig, {}, fun _ h => h, rfl, rfl⟩)⟩

/-! ## 3. `clock_gettime` (`AsmCore.execClockGettimeRel`) -/

/-- `clock_gettime` into uninitialized `fragPtsToUninit args.a1 16` for valid static POSIX clock
    IDs `0..7` (`args.a0.truncate 32`), non-deterministically writing an encoded `Timespec` and
    returning `0#64`. -/
theorem linuxStep_clock_gettime_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hclk : (args.a0.truncate 32).toNat ≤ 7) :
    LinuxSyscallStep env execClockGettimeRel args
      (LinuxMemFrag.fragPtsToUninit args.a1 16) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        ∃ ts : Timespec, f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) (encodeTimespec ts)) := by
  intro m os hva hsig hrel
  obtain ⟨hperm, hcw16⟩ := linuxMemRel_ptsToUninit_canWrite hrel
  have hva16 : args.a1.toNat + TIMESPEC_SIZE ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    refine va_bound_of_userVaMappedCore env.cfg.vaLimit_le hva (by decide) (by decide) fun i hi => ?_
    have hi16 : i < 16 := hi
    have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := args.a1) (i := i) (by omega)
    rw [(hperm _ (by omega)).1]; rfl
  have hnle : ¬ ((args.a0.truncate 32).toNat > 7) := by omega
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execClockGettimeRel env.abi args m os P ↔
        ∃ ts : Timespec, P (SyscallResult.retVal (m.writeBytes args.a1 (encodeTimespec ts)) os 0#64) :=
    fun P => by
      unfold execClockGettimeRel
      simp only [hnle, ↓reduceIte, hva16, decide_true, hcw16, Bool.not_true, Bool.false_eq_true]
  refine ⟨⟨SyscallResult.retVal (m.writeBytes args.a1 (encodeTimespec {})) os 0#64,
      fun P hP => (hstep_iff P).mpr ⟨{}, hP⟩⟩,
    fun P hP => ?_⟩
  obtain ⟨ts, hPr⟩ := (hstep_iff P).mp hP
  have hlen := length_encodeTimespec ts
  refine ⟨SyscallResult.retVal (m.writeBytes args.a1 (encodeTimespec ts)) os 0#64, hPr,
    LinuxMem.writeBytes_keepsFrozen (hlen.symm ▸ hcw16),
    Or.inr (Or.inr ⟨rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva args.a1 (encodeTimespec ts),
      hsig, LinuxMemFrag.fragPtsTo args.a1 (.own 1) (encodeTimespec ts),
      fun frame hfr => linuxMemRel_upd_uninit_writeBytes (hlen.symm ▸ hfr),
      rfl, ts, rfl⟩)⟩

/-- `clock_gettime` overwriting initialized 16-byte `fragPtsTo args.a1 (.own 1) oldBytes`. -/
theorem linuxStep_clock_gettime {env : LinuxSyscallEnv} {args : SyscallArgs}
    {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hclk : (args.a0.truncate 32).toNat ≤ 7)
    (hlen : oldBytes.length = 16) :
    LinuxSyscallStep env execClockGettimeRel args
      (LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBytes) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        ∃ ts : Timespec, f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) (encodeTimespec ts)) :=
  linuxSyscallStep_ptsTo_of_uninit hlen (linuxStep_clock_gettime_uninit hclk)

/-! ## 4. `fcntl` (`AsmCore.execFcntl`) -/

/-- `fcntl` with `cmd = F_GETFD` (`1`) on an open `.localFile` or `.localDir` descriptor,
    preserving `fragFdOwn fd dq desc` for any fraction `dq` and returning `FD_CLOEXEC` (`0`/`1`). -/
theorem linuxStep_fcntl_getfd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir ∨ desc.kind = .stdio) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret = (if desc.cloexec then 1#64 else 0#64) ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq hrel
  obtain ⟨_, hsfd⟩ := fdsEntryRel_exists_offset hrelE
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt (hfd ▸ hsfd)
  have hcl : slot.cloexec = desc.cloexec := congrArg FdEntry.cloexec hof
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (if desc.cloexec then 1#64 else 0#64) := by
    unfold execFcntl
    rcases hkind with hk | hk | hk <;>
      simp only [hlu, hof, hcmd, hk, hcl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
    fun _ h => h, rfl, rfl⟩

/-- `fcntl` with `cmd = F_SETFD` (`2`) on an open `.localFile`, `.localDir`, or `.stdio` descriptor,
    updating `cloexec := (args.a2 &&& 1#64) != 0#64` and returning `0#64`. -/
theorem linuxStep_fcntl_setfd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir ∨ desc.kind = .stdio) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1)
          { desc with cloexec := (args.a2 &&& 1#64) != 0#64 }) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq hrel
  obtain ⟨_, hsfd⟩ := fdsEntryRel_exists_offset hrelE
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt (hfd ▸ hsfd)
  have hcmd_ne : (F_SETFD_W32 == F_GETFD_W32) = false := by decide
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m (os.setFs (os.fs.setFdCloexec fd ((args.a2 &&& 1#64) != 0#64))) 0#64 := by
    unfold execFcntl
    rcases hkind with hk | hk | hk <;>
      simp only [hlu, hfd, hof, hcmd, hk, hcmd_ne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) { desc with cloexec := (args.a2 &&& 1#64) != 0#64 },
    fun _ hfr => linuxMemRel_upd_fd_cloexec hfr, rfl, rfl⟩

/-- `fcntl` with `cmd = F_GETFL` (`3`) on an open `.localFile` or `.localDir` descriptor,
    preserving `fragFdOwn fd dq desc` for any fraction `dq` and returning
    `fdStatusFlags env.abi desc`. -/
theorem linuxStep_fcntl_getfl {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_GETFL_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret = fdStatusFlags env.abi desc ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hne_stdio : desc.kind ≠ .stdio := by rcases hkind with hk | hk <;> simp [hk]
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio hne_stdio hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt (hfd ▸ hsfd)
  have hne1 : (F_GETFL_W32 == F_GETFD_W32) = false := by decide
  have hne2 : (F_GETFL_W32 == F_SETFD_W32) = false := by decide
  have hne3 : (F_GETFL_W32 == F_DUPFD_W32 || F_GETFL_W32 == F_DUPFD_CLOEXEC_W32) = false := by decide
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (fdStatusFlags env.abi desc) := by
    unfold execFcntl
    rcases hkind with hk | hk
    · simp only [hlu, hof, hcmd, hk, hne1, hne2, hne3, Bool.false_eq_true, beq_self_eq_true,
        ↓reduceIte, show (FdKind.localFile == .stdio) = false from rfl]
    · simp only [hlu, hof, hcmd, hk, hne1, hne2, hne3, Bool.false_eq_true, beq_self_eq_true,
        ↓reduceIte, show (FdKind.localDir == .stdio) = false from rfl]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
    fun _ h => h, rfl, rfl⟩

/-- Every value returned by `stdioStatusFlags` is non-negative (`< 2 ^ 31`, sign bit 0 in 32-bit)
    whenever `abi.oLargefile < 2 ^ 31`. -/
theorem stdioStatusFlags_nonneg {abi : SyscallAbi} {fs : FsState} {fd : BitVec 64} {desc : FdEntry}
    (hlarge : abi.oLargefile.toNat < 2 ^ 31) :
    (stdioStatusFlags abi fs fd desc).toNat < 2 ^ 31 ∧
      ((stdioStatusFlags abi fs fd desc).truncate 32).msb = false := by
  have hmsb_of_lt : ∀ x : BitVec 64, x.toNat < 2 ^ 31 → (x.truncate 32).msb = false := by
    intro x hlt
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hmod : x.toNat % 2 ^ 32 = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact decide_eq_false (by omega)
  have hlt : (stdioStatusFlags abi fs fd desc).toNat < 2 ^ 31 := by
    unfold stdioStatusFlags
    have hacc : ∀ m : FdAccessMode, (match m with | .rdonly => (0#64 : BitVec 64) | .wronly => 1#64 | .rdwr => 2#64).toNat < 2 ^ 31 := by
      intro m; cases m <;> decide
    dsimp only
    split
    · rename_i fl _
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      have hfl := fl.isLt
      rw [Nat.mod_eq_of_lt (by omega)]; exact hfl
    · cases fs.stdioKindOf fd desc with
      | pipe => exact hacc desc.accMode
      | tty | regFile =>
        have hor : ∀ a b : BitVec 64, a.toNat < 2 ^ 31 → b.toNat < 2 ^ 31 → (a ||| b).toNat < 2 ^ 31 := by
          intro a b ha hb
          rw [BitVec.toNat_or]
          exact Nat.or_lt_two_pow ha hb
        exact hor _ _ (hacc desc.accMode) hlarge
  exact ⟨hlt, hmsb_of_lt _ hlt⟩

/-- `fcntl` with `cmd = F_GETFL` (`3`) on an open `.stdio` descriptor `fd ≥ 1`, preserving
    `fragFdOwn fd dq desc` and returning a non-negative 32-bit status flags word
    (`ret.toNat < 2 ^ 31` and `(ret.truncate 32).msb = false`). -/
theorem linuxStep_fcntl_getfl_stdio_fd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : args.a1.truncate 32 = F_GETFL_W32)
    (hkind : desc.kind = .stdio)
    (hlarge : env.abi.oLargefile.toNat < 2 ^ 31) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq hrel
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt (hfd ▸ hsfd)
  have hne1 : (F_GETFL_W32 == F_GETFD_W32) = false := by decide
  have hne2 : (F_GETFL_W32 == F_SETFD_W32) = false := by decide
  have hne3 : (F_GETFL_W32 == F_DUPFD_W32 || F_GETFL_W32 == F_DUPFD_CLOEXEC_W32) = false := by decide
  let desc' : FdEntry := { desc with offset := off' }
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (stdioStatusFlags env.abi os.fs fd desc') := by
    unfold execFcntl
    simp only [hlu, hfd, hof, desc', hcmd, hkind, hne1, hne2, hne3, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte, show (FdKind.stdio == FdKind.stdio) = true from rfl]
  rw [heq]
  obtain ⟨hlt, hmsb⟩ := stdioStatusFlags_nonneg (fs := os.fs) (fd := fd) (desc := desc') hlarge
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
    fun _ h => h, hlt, hmsb, rfl⟩

/-- `fcntl` on a negative 32-bit descriptor (`args.a0.truncate 32 <s 0`), returning `-EBADF`. -/
theorem linuxStep_fcntl_neg_ebadf {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hneg : (args.a0.truncate 32).slt 0#32 = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args {} onExit onOom
      (fun ret f => ret = -EBADF ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun m os _ _ => by
    unfold execFcntl; rw [fs_lookupFdSlot_neg hneg]; rfl

/-! ## 5. `fstat` (`AsmCore.execFstat`) -/

/-- `fstat` on an open `.localFile` or `.localDir` descriptor into uninitialized
    `fragPtsToUninit args.a1 env.statLen`, writing
    `env.abi.encodeStat desc.ino inode (tree.linkCount desc.ino)` and returning `0#64`. -/
theorem linuxStep_fstat_file_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {tree : FsTree}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let inode :=
      match tree.inodes desc.ino with
      | some i => i
      | none   => if desc.kind == .localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
    let statBytes := env.abi.encodeStat desc.ino inode (tree.linkCount desc.ino)
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn fd dqFd desc •
       (LinuxMemFrag.fragFsTree dqFs tree •
        LinuxMemFrag.fragPtsToUninit args.a1 env.statLen : LinuxMemFrag)) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dqFd desc •
            (LinuxMemFrag.fragFsTree dqFs tree •
             LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes : LinuxMemFrag)) := by
  intro inode statBytes
  generalize hbs_def : statBytes = bs
  have hbs_len : bs.length = env.statLen := by
    rw [← hbs_def]; exact env.length_encodeStat desc.ino inode (tree.linkCount desc.ino)
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hne_stdio : desc.kind ≠ .stdio := by rcases hkind with hk | hk <;> simp [hk]
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio hne_stdio (linuxMemRel_mono_left hrel)
  obtain ⟨_, htree⟩ := linuxMemRel_fsTree_eq
    (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have hrel_u := linuxMemRel_mono_right (linuxMemRel_mono_right hrel)
  obtain ⟨hperm, hcw⟩ := linuxMemRel_ptsToUninit_canWrite hrel_u
  have hlen64 := linuxMemRel_ptsToUninit_len_le hrel_u
  have hva_stat : args.a1.toNat + env.statLen ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    refine va_bound_of_userVaMappedCore env.cfg.vaLimit_le hva env.statLen_pos hlen64 fun i hi => ?_
    have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := args.a1) (i := i) (by omega)
    rw [(hperm _ (by omega)).1]; rfl
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hk_bad : (!(desc.kind == .localFile || desc.kind == .localDir ||
      desc.kind == .memfd || desc.kind == .oPath)) = false := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have hk_ns : (desc.kind == .stdio) = false := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have hk_nu : (desc.kind == .devUrandom) = false := by
    rcases hkind with hk | hk <;> (rw [hk]; decide)
  have heq : execFstat env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 bs) os 0#64 := by
    unfold execFstat
    rw [hlu]
    simp only [Bool.false_eq_true, ↓reduceIte, hk_ns, hk_nu, hk_bad, htree]
    change (if !decide (args.a1.toNat + statBytes.length ≤ env.abi.userVaLimit.toNat) then _
            else if !m.canWrite args.a1 statBytes.length then _
            else SyscallResult.retVal (m.writeBytes args.a1 statBytes) os 0#64) = _
    simp only [hbs_def, hbs_len, hva_stat, decide_true, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  refine ⟨LinuxMem.writeBytes_keepsFrozen (hbs_len.symm ▸ hcw), rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a1 bs, hsig,
    LinuxMemFrag.fragFdOwn fd dqFd desc •
      (LinuxMemFrag.fragFsTree dqFs tree •
       LinuxMemFrag.fragPtsTo args.a1 (.own 1) bs : LinuxMemFrag),
    fun frame hfr => ?_, rfl, rfl⟩
  have hperm_in : ∀ (a b c d : LinuxMemFrag),
      (a • (b • c : LinuxMemFrag)) • d = c • (a • (b • d : LinuxMemFrag)) := fun _ _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c d : LinuxMemFrag),
      c • (a • (b • d : LinuxMemFrag)) = (a • (b • c : LinuxMemFrag)) • d := fun _ _ _ _ => by ac_rfl
  rw [← hperm_out]
  exact linuxMemRel_upd_uninit_writeBytes (hperm_in _ _ _ _ ▸ hbs_len.symm ▸ hfr)

/-- `fstat` overwriting initialized `env.statLen`-byte `fragPtsTo args.a1 (.own 1) oldBytes`. -/
theorem linuxStep_fstat_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {tree : FsTree} {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hlen : oldBytes.length = env.statLen) :
    let inode :=
      match tree.inodes desc.ino with
      | some i => i
      | none   => if desc.kind == .localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
    let statBytes := env.abi.encodeStat desc.ino inode (tree.linkCount desc.ino)
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn fd dqFd desc •
       (LinuxMemFrag.fragFsTree dqFs tree •
        LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBytes : LinuxMemFrag)) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dqFd desc •
            (LinuxMemFrag.fragFsTree dqFs tree •
             LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes : LinuxMemFrag)) := by
  refine linuxSyscallStep_weaken_pre (fun m os frame hfr => ?_)
    (linuxStep_fstat_file_uninit hfd hfd_lt hkind)
  have hperm_in : ∀ (a b c d : LinuxMemFrag),
      (a • (b • c : LinuxMemFrag)) • d = c • (a • (b • d : LinuxMemFrag)) := fun _ _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c d : LinuxMemFrag),
      c • (a • (b • d : LinuxMemFrag)) = (a • (b • c : LinuxMemFrag)) • d := fun _ _ _ _ => by ac_rfl
  rw [← hlen, ← hperm_out]
  exact linuxMemRel_ptsTo_to_uninit (hperm_in _ _ _ _ ▸ hfr)

/-- `fstat` on a negative 32-bit descriptor (`args.a0.truncate 32 <s 0`), returning `-EBADF`. -/
theorem linuxStep_fstat_neg_ebadf {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hneg : (args.a0.truncate 32).slt 0#32 = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args {} onExit onOom
      (fun ret f => ret = -EBADF ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun m os _ _ => by
    unfold execFstat; rw [fs_lookupFd_neg hneg]; rfl

/-! ## 6. `lseek` (`AsmCore.execLseek`) -/

private theorem ite_lseek_bounds {α : Type} (x : Int) (e1 e2 ok : α)
    (h0 : 0 ≤ x) (hlt : x < (FS_SAFE_MAX_FILESIZE : Int)) :
    (if (decide (x < 0) || decide (x ≥ 2 ^ 63)) = true then e1
     else if decide (x ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = true then e2
     else ok) = ok := by
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hb : (decide (x < 0) || decide (x ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hs : decide (x ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by change ¬ (x ≥ (FS_SAFE_MAX_FILESIZE : Int)); omega)
  simp only [hb, hs, Bool.false_eq_true, ↓reduceIte]

/-- `lseek` with `whence = SEEK_SET` (`0`) on an open `.localFile` descriptor, setting
    `offset := args.a1.toNat` (`args.a1.toNat < FS_SAFE_MAX_FILESIZE`) without requiring
    `fragFsEntries`. -/
theorem linuxStep_lseek_set {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : args.a2.truncate 32 = SEEK_SET_W32)
    (hoff : args.a1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) := by
  refine linuxStep_upd_fdOwn (by simp [hkind]) fun m os hsfd => ?_
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have ha1_int : args.a1.toInt = (args.a1.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * args.a1.toNat < 2 ^ 64 by omega]
  have h34 : (SEEK_SET_W32 == 3#32 || SEEK_SET_W32 == 4#32) = false := by decide
  have hbad_off : ((args.a1.toNat : Int) < 0 || (args.a1.toNat : Int) ≥ 2 ^ 63) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsafe_off : decide ((args.a1.toNat : Int) ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by change ¬ ((args.a1.toNat : Int) ≥ (FS_SAFE_MAX_FILESIZE : Int)); omega)
  unfold execLseek
  simp only [hlu, hwhence, ha1_int, Bool.false_eq_true, ↓reduceIte, hkind,
    show (FdKind.localFile == .stdio) = false from rfl,
    show (FdKind.localFile == .oPath) = false from rfl,
    show (FdKind.localFile == .devUrandom) = false from rfl,
    show (FdKind.localFile == .localDir) = false from rfl,
    show (FdKind.localFile == .localFile) = true from rfl,
    Bool.true_or, Bool.not_true, h34, SEEK_SET_W32, beq_self_eq_true, Int.zero_add, Int.toNat_natCast,
    hbad_off, hsafe_off]

/-- `lseek` with `whence = SEEK_CUR` (`1`) on an open `.localFile` descriptor, updating
    `offset := ((desc.offset : Int) + args.a1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE`
    without requiring `fragFsEntries`. -/
theorem linuxStep_lseek_cur {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + args.a1.toInt)
    (hnew_lt : (desc.offset : Int) + args.a1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos }) := by
  refine linuxStep_upd_fdOwn (by simp [hkind]) fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have h34 : (SEEK_CUR_W32 == 3#32 || SEEK_CUR_W32 == 4#32) = false := by decide
  have h10 : (SEEK_CUR_W32 == SEEK_SET_W32) = false := by decide
  unfold execLseek
  simp only [hlu, hwhence, Bool.false_eq_true, ↓reduceIte, hkind,
    show (FdKind.localFile == .stdio) = false from rfl,
    show (FdKind.localFile == .oPath) = false from rfl,
    show (FdKind.localFile == .devUrandom) = false from rfl,
    show (FdKind.localFile == .localDir) = false from rfl,
    show (FdKind.localFile == .localFile) = true from rfl,
    Bool.true_or, Bool.not_true, h34, h10, SEEK_CUR_W32, beq_self_eq_true]
  exact ite_lseek_bounds (Int.ofNat desc.offset + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt

/-- Unified `lseek` on an open `.localFile` descriptor across `SEEK_SET` (`0`), `SEEK_CUR` (`1`),
    and `SEEK_END` (`2`) below `FS_SAFE_MAX_FILESIZE`, updating
    `offset := ((base : Int) + args.a1.toInt).toNat` and returning `BitVec.ofNat 64 newPos`. -/
theorem linuxStep_lseek_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {tree : FsTree} {base : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hbase : lseekBaseOffset tree desc (args.a2.truncate 32) = some base)
    (hnew_nonneg : 0 ≤ (base : Int) + args.a1.toInt)
    (hnew_lt : (base : Int) + args.a1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((base : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       LinuxMemFrag.fragFsTree dqFs tree) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos } •
            LinuxMemFrag.fragFsTree dqFs tree) := by
  intro newPos
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) (linuxMemRel_mono_left hrel)
  obtain ⟨_, htree⟩ := linuxMemRel_fsTree_eq (linuxMemRel_mono_right hrel)
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  let desc' : FdEntry := { desc with offset := newPos }
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m (os.setFs (os.fs.setFd fd (some desc'))) (BitVec.ofNat 64 newPos) := by
    unfold execLseek
    simp only [hlu, desc', newPos, Bool.false_eq_true, ↓reduceIte, hkind,
      show (FdKind.localFile == .stdio) = false from rfl,
      show (FdKind.localFile == .oPath) = false from rfl,
      show (FdKind.localFile == .devUrandom) = false from rfl,
      show (FdKind.localFile == .localDir) = false from rfl,
      show (FdKind.localFile == .localFile) = true from rfl,
      Bool.true_or, Bool.not_true, htree]
    unfold lseekBaseOffset at hbase
    simp only [SEEK_SET, SEEK_CUR, SEEK_END] at hbase
    by_cases h0 : args.a2.truncate 32 == 0#32
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hbase; subst hbase
      rw [eq_of_beq h0]
      have hd0 : (0#32 == 3#32 || 0#32 == 4#32) = false := by decide
      simp only [hd0, SEEK_SET, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact ite_lseek_bounds (0 + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
    · by_cases h1 : args.a2.truncate 32 == 1#32
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbase
        subst hbase
        rw [eq_of_beq h1]
        have hd1 : (1#32 == 3#32 || 1#32 == 4#32) = false := by decide
        have hd10 : (1#32 == 0#32) = false := by decide
        simp only [hd1, SEEK_SET, SEEK_CUR, hd10, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact ite_lseek_bounds (Int.ofNat desc.offset + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
      · by_cases h2 : args.a2.truncate 32 == 2#32
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbase
          subst hbase
          rw [eq_of_beq h2]
          have hd2 : (2#32 == 3#32 || 2#32 == 4#32) = false := by decide
          have hd20 : (2#32 == 0#32) = false := by decide
          have hd21 : (2#32 == 1#32) = false := by decide
          simp only [hd2, SEEK_SET, SEEK_CUR, SEEK_END, hd20, hd21, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte]
          cases hin : tree.inodes desc.ino with
          | none =>
            simp only [hin] at hnew_nonneg hnew_lt ⊢
            exact ite_lseek_bounds (0 + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
          | some inode =>
            simp only [hin] at hnew_nonneg hnew_lt ⊢
            exact ite_lseek_bounds ((inode.content.size : Int) + args.a1.toInt) _ _ _ hnew_nonneg hnew_lt
        · simp [h0, h1, h2] at hbase
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) desc' • LinuxMemFrag.fragFsTree dqFs tree,
    fun frame hfr => ?_, rfl, rfl⟩
  have hperm_in :
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc • LinuxMemFrag.fragFsTree dqFs tree) • frame =
      LinuxMemFrag.fragFdOwn fd (.own 1) desc • (LinuxMemFrag.fragFsTree dqFs tree • frame) := by
    ac_rfl
  have hperm_out :
      LinuxMemFrag.fragFdOwn fd (.own 1) desc' • (LinuxMemFrag.fragFsTree dqFs tree • frame) =
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • LinuxMemFrag.fragFsTree dqFs tree) • frame := by
    ac_rfl
  rw [← hperm_out]
  exact linuxMemRel_upd_fd (hperm_in ▸ hfr) (hns := by simp [hkind])

/-- `lseek` with `whence = SEEK_END` (`2`) on an open `.localFile` descriptor, updating
    `offset := ((fileLen : Int) + args.a1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE` against
    `fragFsTree dqFs tree`. -/
theorem linuxStep_lseek_end {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {tree : FsTree}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : args.a2.truncate 32 = SEEK_END_W32)
    (hnew_nonneg :
      0 ≤ ((match tree.inodes desc.ino with | some inode => inode.content.size | none => 0 : Nat) : Int) + args.a1.toInt)
    (hnew_lt :
      ((match tree.inodes desc.ino with | some inode => inode.content.size | none => 0 : Nat) : Int) + args.a1.toInt <
        (FS_SAFE_MAX_FILESIZE : Int)) :
    let fileLen : Nat := match tree.inodes desc.ino with | some inode => inode.content.size | none => 0
    let newPos := ((fileLen : Int) + args.a1.toInt).toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       LinuxMemFrag.fragFsTree dqFs tree) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos } •
            LinuxMemFrag.fragFsTree dqFs tree) :=
  linuxStep_lseek_file (tree := tree) hfd hfd_lt hkind
    (by
      unfold lseekBaseOffset
      rw [hwhence]
      rfl)
    hnew_nonneg hnew_lt

/-- `lseek` on a negative 32-bit descriptor (`args.a0.truncate 32 <s 0`), returning `-EBADF`. -/
theorem linuxStep_lseek_neg_ebadf {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hneg : (args.a0.truncate 32).slt 0#32 = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args {} onExit onOom
      (fun ret f => ret = -EBADF ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun m os _ _ => by
    unfold execLseek; simp only [fs_lookupFd_neg hneg]; rfl

/-- `lseek` with `whence = SEEK_SET` (`0`) on an open `.localDir` descriptor, setting
    `offset := args.a1.toNat` (`args.a1.toNat < 2 ^ 63`) without requiring `fragFsEntries`. -/
theorem linuxStep_lseek_dir_set {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_SET_W32)
    (hoff : args.a1.toNat < 2 ^ 63) :
    let newPos := args.a1.toNat
    let newSnap := if newPos == 0 then none else desc.dirSnapshot
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos, dirSnapshot := newSnap }) := by
  refine linuxStep_upd_fdOwn (by simp [hkind]) fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have ha1_int : args.a1.toInt = (args.a1.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * args.a1.toNat < 2 ^ 64 by omega]
  have hbad_off : ((args.a1.toNat : Int) < 0 || (args.a1.toNat : Int) ≥ 2 ^ 63) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold execLseek
  simp only [hlu, hwhence, ha1_int, Bool.false_eq_true, ↓reduceIte, hkind,
    show (FdKind.localDir == .stdio) = false from rfl,
    show (FdKind.localDir == .oPath) = false from rfl,
    show (FdKind.localDir == .devUrandom) = false from rfl,
    show (FdKind.localDir == .localDir) = true from rfl,
    SEEK_SET_W32, beq_self_eq_true, Bool.true_or, Int.zero_add, Int.toNat_natCast, hbad_off]

/-- `lseek` with `whence = SEEK_CUR` (`1`) on an open `.localDir` descriptor, updating
    `offset := ((desc.offset : Int) + args.a1.toInt).toNat` below `2 ^ 63` without requiring
    `fragFsEntries`. -/
theorem linuxStep_lseek_dir_cur {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + args.a1.toInt)
    (hnew_lt : (desc.offset : Int) + args.a1.toInt < 2 ^ 63) :
    let newPos := ((desc.offset : Int) + args.a1.toInt).toNat
    let newSnap := if newPos == 0 then none else desc.dirSnapshot
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos, dirSnapshot := newSnap }) := by
  refine linuxStep_upd_fdOwn (by simp [hkind]) fun m os hsfd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have h10 : (SEEK_CUR_W32 == SEEK_SET_W32) = false := by decide
  have hbad_off : (decide ((Int.ofNat desc.offset + args.a1.toInt) < 0) ||
      decide ((Int.ofNat desc.offset + args.a1.toInt) ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    change ¬ ((desc.offset : Int) + args.a1.toInt < 0) ∧
      ¬ ((desc.offset : Int) + args.a1.toInt ≥ 2 ^ 63)
    omega
  unfold execLseek
  simp only [hlu, hwhence, Bool.false_eq_true, ↓reduceIte, hkind,
    show (FdKind.localDir == .stdio) = false from rfl,
    show (FdKind.localDir == .oPath) = false from rfl,
    show (FdKind.localDir == .devUrandom) = false from rfl,
    show (FdKind.localDir == .localDir) = true from rfl,
    h10, SEEK_CUR_W32, beq_self_eq_true, Bool.false_or, hbad_off]
  rfl

/-- `lseek` returning `-EINVAL` on an open `.localDir` descriptor (negative `SEEK_SET` offset,
    negative or `≥ 2^63` `SEEK_CUR` result, or unknown `whence ∉ 0..4`), preserving
    `fragFdOwn fd dq desc` for any fraction `dq`. -/
theorem linuxStep_lseek_dir_einval {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hbad :
      (args.a2.truncate 32 = SEEK_SET_W32 ∧ args.a1.toInt < 0) ∨
      (args.a2.truncate 32 = SEEK_CUR_W32 ∧
        ((desc.offset : Int) + args.a1.toInt < 0 ∨ (desc.offset : Int) + args.a1.toInt ≥ 2 ^ 63)) ∨
      (args.a2.truncate 32 ≠ 0#32 ∧ args.a2.truncate 32 ≠ 1#32 ∧
       args.a2.truncate 32 ≠ 2#32 ∧ args.a2.truncate 32 ≠ 3#32 ∧
       args.a2.truncate 32 ≠ 4#32)) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f => ret = -EINVAL ∧ f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have heq : execLseek env.abi args m os = SyscallResult.retVal m os (-EINVAL) := by
    unfold execLseek
    simp only [hlu, Bool.false_eq_true, ↓reduceIte, hkind,
      show (FdKind.localDir == .stdio) = false from rfl,
      show (FdKind.localDir == .oPath) = false from rfl,
      show (FdKind.localDir == .devUrandom) = false from rfl,
      show (FdKind.localDir == .localDir) = true from rfl]
    rcases hbad with ⟨hw, hneg⟩ | ⟨hw, hbounds⟩ | ⟨h0, h1, h2, h3, h4⟩
    · have hb : (decide (args.a1.toInt < 0) || decide (args.a1.toInt ≥ 2 ^ 63)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hneg
      simp only [hw, SEEK_SET_W32, beq_self_eq_true, Bool.true_or, ↓reduceIte, Int.zero_add, hb]
    · have h10 : (SEEK_CUR_W32 == SEEK_SET_W32) = false := by decide
      have hb : (decide ((Int.ofNat desc.offset + args.a1.toInt) < 0) ||
                 decide ((Int.ofNat desc.offset + args.a1.toInt) ≥ 2 ^ 63)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        change (desc.offset : Int) + args.a1.toInt < 0 ∨ (desc.offset : Int) + args.a1.toInt ≥ 2 ^ 63
        exact hbounds
      simp only [hw, h10, SEEK_CUR_W32, beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hb]
    · have hb0 : (args.a2.truncate 32 == SEEK_SET_W32) = false := beq_false_of_ne h0
      have hb1 : (args.a2.truncate 32 == SEEK_CUR_W32) = false := beq_false_of_ne h1
      have hb2 : (args.a2.truncate 32 == SEEK_END_W32) = false := beq_false_of_ne h2
      have hb3 : (args.a2.truncate 32 == 3#32) = false := beq_false_of_ne h3
      have hb4 : (args.a2.truncate 32 == 4#32) = false := beq_false_of_ne h4
      simp only [SEEK_SET_W32, SEEK_CUR_W32, SEEK_END_W32] at hb0 hb1 hb2
      simp only [hb0, hb1, hb2, hb3, hb4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, rfl, rfl⟩

/-- `lseek` with `whence = SEEK_SET` (`0`) on an open `.localFile` or `.localDir` descriptor,
    setting `offset := args.a1.toNat` (`args.a1.toNat < FS_SAFE_MAX_FILESIZE`). -/
theorem linuxStep_lseek_set_or_dir {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_SET_W32)
    (hoff : args.a1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := args.a1.toNat
    let newSnap := if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos, dirSnapshot := newSnap }) :=
  hkind.elim
    (fun hk => by
      have h := linuxStep_lseek_set (env := env) (onExit := onExit) (onOom := onOom) hfd hfd_lt hk hwhence hoff
      have hsnap : (if desc.kind == .localDir && args.a1.toNat == 0 then none else desc.dirSnapshot) =
          desc.dirSnapshot := by
        rw [hk]; rfl
      have hdesc : ({ desc with offset := args.a1.toNat, dirSnapshot := desc.dirSnapshot } : FdEntry) =
          { desc with offset := args.a1.toNat } := by
        cases desc; rfl
      simpa only [hsnap, hdesc] using h)
    (fun hk => by
      have h := linuxStep_lseek_dir_set (env := env) (onExit := onExit) (onOom := onOom) hfd hfd_lt hk hwhence
        (by have : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl; omega)
      have hsnap : (if desc.kind == .localDir && args.a1.toNat == 0 then none else desc.dirSnapshot) =
          (if args.a1.toNat == 0 then none else desc.dirSnapshot) := by
        rw [hk]; rfl
      simpa only [hsnap] using h)

/-- `lseek` with `whence = SEEK_CUR` (`1`) on an open `.localFile` or `.localDir` descriptor,
    updating `offset := ((desc.offset : Int) + args.a1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE`. -/
theorem linuxStep_lseek_cur_or_dir {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + args.a1.toInt)
    (hnew_lt : (desc.offset : Int) + args.a1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + args.a1.toInt).toNat
    let newSnap := if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 newPos ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newPos, dirSnapshot := newSnap }) :=
  hkind.elim
    (fun hk => by
      have h := linuxStep_lseek_cur (env := env) (onExit := onExit) (onOom := onOom) hfd hfd_lt hk hwhence hnew_nonneg hnew_lt
      have hsnap : (if desc.kind == .localDir && ((desc.offset : Int) + args.a1.toInt).toNat == 0 then none else desc.dirSnapshot) =
          desc.dirSnapshot := by
        rw [hk]; rfl
      have hdesc : ({ desc with offset := ((desc.offset : Int) + args.a1.toInt).toNat, dirSnapshot := desc.dirSnapshot } : FdEntry) =
          { desc with offset := ((desc.offset : Int) + args.a1.toInt).toNat } := by
        cases desc; rfl
      simpa only [hsnap, hdesc] using h)
    (fun hk => by
      have h := linuxStep_lseek_dir_cur (env := env) (onExit := onExit) (onOom := onOom) hfd hfd_lt hk hwhence hnew_nonneg
        (by have : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl; omega)
      have hsnap : (if desc.kind == .localDir && ((desc.offset : Int) + args.a1.toInt).toNat == 0 then none else desc.dirSnapshot) =
          (if ((desc.offset : Int) + args.a1.toInt).toNat == 0 then none else desc.dirSnapshot) := by
        rw [hk]; rfl
      simpa only [hsnap] using h)

/-! ## 7. Read-Only `/dev/urandom` (`execReadRel`, `execPread64Rel`, `execLseek`, `execFstat`) -/

private theorem execDevUrandomReadRel_iff_of_canWrite {env : LinuxSyscallEnv}
    {m : Memory} {os : LinuxOsState} {buf count : BitVec 64} {pos : Nat} {acc : FdAccessMode}
    (hva : UserVaMappedCore env.cfg.vaLimit m)
    (hreadable : acc.canRead = true)
    (hlfs : pos + count.toNat ≤ MAX_LFS_FILESIZE)
    (hcount : count.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < count.toNat)
    (hcw : m.canWrite buf count.toNat = true)
    (P : SyscallResult → Prop) :
    execDevUrandomReadRel env.abi buf count pos acc m os P ↔
      ∃ outBytes : List (BitVec 8), outBytes.length = count.toNat ∧
        P (SyscallResult.retVal (m.writeBytes buf outBytes) os count) := by
  have hva_buf : buf.toNat + count.toNat ≤ env.cfg.vaLimit :=
    va_bound_of_canWriteCore env.cfg.vaLimit_le hva hpos (Nat.le_of_lt count.isLt) hcw
  have hva_f : decide (buf.toNat + count.toNat > env.abi.userVaLimit.toNat) = false := by
    rw [env.vaLimit_eq]; exact decide_eq_false (Nat.not_lt.mpr hva_buf)
  have hlfs_f : decide (pos + count.toNat > MAX_LFS_FILESIZE) = false :=
    decide_eq_false (Nat.not_lt.mpr hlfs)
  have hcnt0 : (count.toNat == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hpos)
  unfold execDevUrandomReadRel
  simp only [hreadable, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hva_f, hlfs_f,
    Nat.min_eq_left hcount, hcnt0, hcw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem linuxStep_devUrandom_read_common {env : LinuxSyscallEnv}
    {h : SyscallHandlerRel} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry} {pos : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hreadable : desc.accMode.canRead = true)
    (hlfs : pos + args.a2.toNat ≤ MAX_LFS_FILESIZE)
    (hcount : args.a2.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < args.a2.toNat)
    (hred : ∀ (m : Memory) (os : LinuxOsState) (P : SyscallResult → Prop),
      LinuxMemRel env.cfg m os (LinuxMemFrag.fragFdOwn fd dq desc) →
      (h env.abi args m os P ↔
        execDevUrandomReadRel env.abi args.a1 args.a2 pos desc.accMode m os P)) :
    LinuxSyscallStep env h args
      (LinuxMemFrag.fragFdOwn fd dq desc •
       LinuxMemFrag.fragPtsToUninit args.a1 args.a2.toNat) onExit onOom
      (fun ret f =>
        ∃ outBytes : List (BitVec 8), outBytes.length = args.a2.toNat ∧
          ret = args.a2 ∧
          f = LinuxMemFrag.fragFdOwn fd dq desc •
              LinuxMemFrag.fragPtsTo args.a1 (.own 1) outBytes) := by
  intro m os hva hsig hrel
  have hrel_fd := linuxMemRel_mono_left hrel
  obtain ⟨_, hcw⟩ := linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_right hrel)
  have hstep_iff : ∀ P : SyscallResult → Prop,
      h env.abi args m os P ↔
        ∃ outBytes : List (BitVec 8), outBytes.length = args.a2.toNat ∧
          P (SyscallResult.retVal (m.writeBytes args.a1 outBytes) os args.a2) := fun P =>
    (hred m os P hrel_fd).trans
      (execDevUrandomReadRel_iff_of_canWrite hva hreadable hlfs hcount hpos hcw P)
  refine ⟨⟨SyscallResult.retVal (m.writeBytes args.a1 (List.replicate args.a2.toNat 0#8)) os args.a2,
      fun P hP => (hstep_iff P).mpr ⟨List.replicate args.a2.toNat 0#8, List.length_replicate, hP⟩⟩,
    fun P hP => ?_⟩
  obtain ⟨outBytes, hlen, hPr⟩ := (hstep_iff P).mp hP
  refine ⟨SyscallResult.retVal (m.writeBytes args.a1 outBytes) os args.a2, hPr,
    LinuxMem.writeBytes_keepsFrozen (hlen.symm ▸ hcw),
    Or.inr (Or.inr ⟨rfl, rfl, rfl, LinuxMem.writeBytes_userVaMapped hva args.a1 outBytes, hsig,
      LinuxMemFrag.fragFdOwn fd dq desc • LinuxMemFrag.fragPtsTo args.a1 (.own 1) outBytes,
      fun frame hfr => ?_, outBytes, hlen, rfl, rfl⟩)⟩
  have hperm_in : ∀ (a b c : LinuxMemFrag), (a • b) • c = b • (a • c) := fun _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c : LinuxMemFrag), b • (a • c) = (a • b) • c := fun _ _ _ => by ac_rfl
  rw [← hperm_out]
  exact linuxMemRel_upd_uninit_writeBytes (hperm_in _ _ _ ▸ hlen.symm ▸ hfr)

/-- `read` on an open readable `.devUrandom` descriptor with `0 < args.a2.toNat ≤ MAX_RW_COUNT`
    into uninitialized `fragPtsToUninit args.a1 args.a2.toNat`, non-deterministically writing
    `args.a2.toNat` bytes, returning `args.a2`, and preserving `fragFdOwn fd dq desc`. -/
theorem linuxStep_read_devUrandom_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .devUrandom)
    (hreadable : desc.accMode.canRead = true)
    (hcount : args.a2.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < args.a2.toNat := by omega) :
    LinuxSyscallStep env execReadRel args
      (LinuxMemFrag.fragFdOwn fd dq desc •
       LinuxMemFrag.fragPtsToUninit args.a1 args.a2.toNat) onExit onOom
      (fun ret f =>
        ∃ outBytes : List (BitVec 8), outBytes.length = args.a2.toNat ∧
          ret = args.a2 ∧
          f = LinuxMemFrag.fragFdOwn fd dq desc •
              LinuxMemFrag.fragPtsTo args.a1 (.own 1) outBytes) := by
  have hlfs : 0 + args.a2.toNat ≤ MAX_LFS_FILESIZE := by
    have : MAX_RW_COUNT ≤ MAX_LFS_FILESIZE := by decide
    omega
  refine linuxStep_devUrandom_read_common hreadable hlfs hcount hpos fun m os P hrel_fd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd
    (Nat.lt_trans (linuxMemRel_fd_lt_maxOpenFds hrel_fd) (by decide))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) hrel_fd
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  unfold execReadRel
  rw [hlu]
  simp only [↓reduceIte, hkind,
    show (FdKind.devUrandom == .devUrandom) = true from rfl]

/-- `read` on an open readable `.devUrandom` descriptor with `0 < args.a2.toNat ≤ MAX_RW_COUNT`
    overwriting initialized `fragPtsTo args.a1 (.own 1) oldBytes`, preserving `fragFdOwn fd dq desc`. -/
theorem linuxStep_read_devUrandom {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry} {oldBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .devUrandom)
    (hreadable : desc.accMode.canRead = true)
    (hcount : args.a2.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBytes.length = args.a2.toNat)
    (hpos : 0 < args.a2.toNat := by omega) :
    LinuxSyscallStep env execReadRel args
      (LinuxMemFrag.fragFdOwn fd dq desc •
       LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBytes) onExit onOom
      (fun ret f =>
        ∃ outBytes : List (BitVec 8), outBytes.length = args.a2.toNat ∧
          ret = args.a2 ∧
          f = LinuxMemFrag.fragFdOwn fd dq desc •
              LinuxMemFrag.fragPtsTo args.a1 (.own 1) outBytes) := by
  refine linuxSyscallStep_weaken_pre (fun _ _ _ hfr => ?_)
    (linuxStep_read_devUrandom_uninit hfd hkind hreadable hcount hpos)
  have hperm_in : ∀ (a b c : LinuxMemFrag), (a • b) • c = b • (a • c) := fun _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c : LinuxMemFrag), b • (a • c) = (a • b) • c := fun _ _ _ => by ac_rfl
  rw [← hlen, ← hperm_out]
  exact linuxMemRel_ptsTo_to_uninit (hperm_in _ _ _ ▸ hfr)

/-- `read` on an open readable `.devUrandom` descriptor with `count = 0#64` and
    `args.a1.toNat ≤ env.cfg.vaLimit`, returning `0#64` and preserving `fragFdOwn fd dq desc`. -/
theorem linuxStep_read_devUrandom_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .devUrandom)
    (hreadable : desc.accMode.canRead = true)
    (hcount0 : args.a2 = 0#64)
    (hva : args.a1.toNat ≤ env.cfg.vaLimit := by omega) :
    LinuxSyscallStep env execReadRel args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f => ret = 0#64 ∧ f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  intro m os hva_m hsig hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd
    (Nat.lt_trans (linuxMemRel_fd_lt_maxOpenFds hrel) (by decide))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) hrel
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hva_f : decide (args.a1.toNat + (0#64 : BitVec 64).toNat > env.abi.userVaLimit.toNat) = false := by
    rw [env.vaLimit_eq]; exact decide_eq_false (by simp; omega)
  have hlfs_f : decide (0 + (0#64 : BitVec 64).toNat > MAX_LFS_FILESIZE) = false := by decide
  have hstep_iff : ∀ P : SyscallResult → Prop,
      execReadRel env.abi args m os P ↔ P (SyscallResult.retVal m os 0#64) := fun P => by
    unfold execReadRel execDevUrandomReadRel
    rw [hlu]
    simp only [Bool.false_eq_true, ↓reduceIte, hkind,
      show (FdKind.devUrandom == .devUrandom) = true from rfl,
      hreadable, Bool.not_true, hcount0, hva_f, hlfs_f]
    simp
  refine ⟨⟨SyscallResult.retVal m os 0#64, fun P hP => (hstep_iff P).mpr hP⟩, fun P hP => ?_⟩
  exact ⟨SyscallResult.retVal m os 0#64, (hstep_iff P).mp hP, keepsFrozen_refl m,
    Or.inr (Or.inr ⟨rfl, rfl, rfl, hva_m, hsig, LinuxMemFrag.fragFdOwn fd dq desc,
      fun _ h => h, rfl, rfl⟩)⟩

/-- `pread64` on an open readable `.devUrandom` descriptor with non-negative `args.a3`,
    `args.a3.toNat + args.a2.toNat ≤ MAX_LFS_FILESIZE`, and `0 < args.a2.toNat ≤ MAX_RW_COUNT`
    into uninitialized `fragPtsToUninit args.a1 args.a2.toNat`, preserving `fragFdOwn fd dq desc`. -/
theorem linuxStep_pread64_devUrandom_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .devUrandom)
    (hreadable : desc.accMode.canRead = true)
    (hpos_nonneg : args.a3.slt 0#64 = false)
    (hlfs : args.a3.toNat + args.a2.toNat ≤ MAX_LFS_FILESIZE)
    (hcount : args.a2.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < args.a2.toNat := by omega) :
    LinuxSyscallStep env execPread64Rel args
      (LinuxMemFrag.fragFdOwn fd dq desc •
       LinuxMemFrag.fragPtsToUninit args.a1 args.a2.toNat) onExit onOom
      (fun ret f =>
        ∃ outBytes : List (BitVec 8), outBytes.length = args.a2.toNat ∧
          ret = args.a2 ∧
          f = LinuxMemFrag.fragFdOwn fd dq desc •
              LinuxMemFrag.fragPtsTo args.a1 (.own 1) outBytes) := by
  refine linuxStep_devUrandom_read_common hreadable hlfs hcount hpos fun m os P hrel_fd => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd
    (Nat.lt_trans (linuxMemRel_fd_lt_maxOpenFds hrel_fd) (by decide))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) hrel_fd
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  unfold execPread64Rel
  simp only [hpos_nonneg, hlu, Bool.false_eq_true, ↓reduceIte, hkind,
    show (FdKind.devUrandom == .oPath) = false from rfl,
    show (FdKind.devUrandom == .stdio) = false from rfl,
    show (FdKind.devUrandom == .localDir) = false from rfl,
    show (FdKind.devUrandom == .devUrandom) = true from rfl]

/-- `lseek` on an open `.devUrandom` descriptor with valid `whence` (`(args.a2.truncate 32).toNat ≤ 4`),
    returning `BitVec.ofNat 64 desc.offset` and preserving `fragFdOwn fd dq desc`. -/
theorem linuxStep_lseek_devUrandom {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .devUrandom)
    (hwhence : (args.a2.truncate 32).toNat ≤ 4) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret f =>
        ret = BitVec.ofNat 64 desc.offset ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd
    (Nat.lt_trans (linuxMemRel_fd_lt_maxOpenFds hrel) (by decide))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) hrel
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m os (BitVec.ofNat 64 desc.offset) := by
    unfold execLseek
    simp only [hlu, Bool.false_eq_true, ↓reduceIte, hkind,
      show (FdKind.devUrandom == .stdio) = false from rfl,
      show (FdKind.devUrandom == .oPath) = false from rfl,
      show (FdKind.devUrandom == .devUrandom) = true from rfl, hwhence, decide_true]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd dq desc, fun _ h => h, rfl, rfl⟩

/-- `fstat` on an open `.devUrandom` descriptor into uninitialized
    `fragPtsToUninit args.a1 (env.abi.encodeDevStat DEV_URANDOM_MODE DEV_URANDOM_RDEV).length`,
    writing `env.abi.encodeDevStat DEV_URANDOM_MODE DEV_URANDOM_RDEV`, returning `0#64`, and
    preserving `fragFdOwn fd dq desc`. -/
theorem linuxStep_fstat_devUrandom_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .devUrandom) :
    let statBytes := env.abi.encodeDevStat DEV_URANDOM_MODE DEV_URANDOM_RDEV
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn fd dq desc •
       LinuxMemFrag.fragPtsToUninit args.a1 statBytes.length) onExit onOom
      (fun ret f =>
        ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc •
            LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes) := by
  intro statBytes
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel_fd := linuxMemRel_mono_left hrel
  have hslt := slt_zero32_false_of_zeroExtend64 hfd
    (Nat.lt_trans (linuxMemRel_fd_lt_maxOpenFds hrel_fd) (by decide))
  obtain ⟨_, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) hrel_fd
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hrel_u := linuxMemRel_mono_right hrel
  obtain ⟨hperm, hcw⟩ := linuxMemRel_ptsToUninit_canWrite hrel_u
  have hlen64 := linuxMemRel_ptsToUninit_len_le hrel_u
  have hva_stat : args.a1.toNat + statBytes.length ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    refine va_bound_of_userVaMappedCore env.cfg.vaLimit_le hva
      (env.length_encodeDevStat_pos DEV_URANDOM_MODE DEV_URANDOM_RDEV) hlen64 fun i hi => ?_
    have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := args.a1) (i := i) (by omega)
    rw [(hperm _ (by omega)).1]; rfl
  have heq : execFstat env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 statBytes) os 0#64 := by
    unfold execFstat
    rw [hlu]
    dsimp only [statBytes] at hcw hva_stat ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hkind,
      show (FdKind.devUrandom == .stdio) = false from rfl,
      show (FdKind.devUrandom == .devUrandom) = true from rfl,
      hva_stat, decide_true, hcw, Bool.not_true]
  rw [heq]
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcw, rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a1 statBytes, hsig,
    LinuxMemFrag.fragFdOwn fd dq desc • LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes,
    fun frame hfr => ?_, rfl, rfl⟩
  have hperm_in : ∀ (a b c : LinuxMemFrag), (a • b) • c = b • (a • c) := fun _ _ _ => by ac_rfl
  have hperm_out : ∀ (a b c : LinuxMemFrag), b • (a • c) = (a • b) • c := fun _ _ _ => by ac_rfl
  rw [← hperm_out]
  exact linuxMemRel_upd_uninit_writeBytes (hperm_in _ _ _ ▸ hfr)

end AtomSep
