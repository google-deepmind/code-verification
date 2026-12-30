/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Kernel.Exit
public import AsmCore.Syscalls.Kernel.Sys
public import AsmCore.Syscalls.Fs.ReadWrite
public import AsmCore.Syscalls.Fs.Ioctl
public import AsmCore.Syscalls.Fs.Open
public import ProofLib.Core.SyscallArch
import ProofLib.Core.LinuxMemHelpers

/-!
# ISA-Agnostic Basic Linux Syscall Step Theorems (`ProofLib.Core.ModelBasicSyscallsCore`)

- **Layer / Role**: Internal engine syscall proofs (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Proves `LinuxSyscallStep` transitions over `AsmCore.Syscalls` and `LinuxMemFrag` /
  `LinuxMemRel` for basic process, thread, stdio, and simple-FD syscalls (`exit`/`exit_group`,
  `getpid`/`gettid`, `set_tid_address`, `futex` private wake, stdio `write`, stdin `read`,
  regular-file `ioctl`, and dynamic-FD `close`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## Private Range & Fragment Helpers -/

private theorem allPerm_prefix {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.allPerm p addr n = true) :
    m.allPerm p addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allMetaReadable_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.allMetaReadable addr n = true) :
    m.allMetaReadable addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem canRead_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hcr : m.canRead addr n = true) :
    m.canRead addr k = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at hcr ⊢
  exact ⟨allPerm_prefix hk hcr.1, allMetaReadable_prefix hk hcr.2⟩

private theorem canWrite_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hcw : m.canWrite addr n = true) :
    m.canWrite addr k = true :=
  allPerm_prefix hk hcw

private theorem readBytes_take_of_le (m : Memory) :
    ∀ (addr : BitVec 64) (k m0 : Nat), k ≤ m0 → m.readBytes addr k = (m.readBytes addr m0).take k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, h => by omega
  | addr, k + 1, m0 + 1, h =>
    congrArg (m.read8 addr :: ·) (readBytes_take_of_le m (addr + 1#64) k m0 (by omega))

private theorem bitvec_sub_add_eq_sub_sub (a b c : BitVec 64) :
    a - (b + c) = (a - b) - c := by
  have h1 : (a - b) - c + (b + c) = a := by
    rw [show (a - b) - c + (b + c) = ((a - b) - c + c) + b by
      rw [BitVec.add_comm b c, BitVec.add_assoc]]
    rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have h2 := congrArg (· - (b + c)) h1
  simpa only [BitVec.add_sub_cancel] using h2.symm

private theorem sub_add_ofNat_toNat_lt_iff_core {a addr : BitVec 64} {m n : Nat}
    (hmn : m + n ≤ 2 ^ 64) :
    (a - (addr + BitVec.ofNat 64 m)).toNat < n ↔
      (m ≤ (a - addr).toNat ∧ (a - addr).toNat < m + n) := by
  rw [bitvec_sub_add_eq_sub_sub]
  have hd : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
  by_cases hn : n = 0
  · subst hn; omega
  · have hm_lt : m < 2 ^ 64 := by omega
    have hm_toNat : (BitVec.ofNat 64 m).toNat = m := Nat.mod_eq_of_lt hm_lt
    have hdiff : ((a - addr) - BitVec.ofNat 64 m).toNat = (2 ^ 64 - m + (a - addr).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, hm_toNat]
    rw [hdiff]
    by_cases hmd : m ≤ (a - addr).toNat
    · have hmod : (2 ^ 64 - m + (a - addr).toNat) % 2 ^ 64 = (a - addr).toNat - m := by
        have heq : 2 ^ 64 - m + (a - addr).toNat = ((a - addr).toNat - m) + 1 * 2 ^ 64 := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · have hmod : (2 ^ 64 - m + (a - addr).toNat) % 2 ^ 64 = 2 ^ 64 - m + (a - addr).toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega

private theorem fragPtsToUninit_add_core {addr : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64) :
    LinuxMemFrag.fragPtsToUninit addr (m + n) =
      LinuxMemFrag.fragPtsToUninit addr m •
        LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 m) n := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  apply LinuxMemFrag.ext
  · funext a
    change (LinuxMemFrag.fragPtsToUninit addr (m + n)).dataMem a =
      (LinuxMemFrag.fragPtsToUninit addr m).dataMem a •
        (LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 m) n).dataMem a
    simp only [LinuxMemFrag.fragPtsToUninit, h, hm, hn, ↓reduceIte]
    have hiff := sub_add_ofNat_toNat_lt_iff_core (a := a) (addr := addr) h
    by_cases hd1 : (a - addr).toNat < m
    · have hd12 : (a - addr).toNat < m + n := by omega
      have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
        intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
      simp only [hd1, hd12, hnot2, ↓reduceIte]; rfl
    · by_cases hd12 : (a - addr).toNat < m + n
      · have hd2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n := hiff.mpr ⟨by omega, hd12⟩
        simp only [hd1, hd12, hd2, ↓reduceIte]; rfl
      · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
          intro hlt; exact hd12 (hiff.mp hlt).2
        simp only [hd1, hd12, hnot2, ↓reduceIte]; rfl
  · rfl
  · rfl

private theorem linuxMemRel_ptsTo_to_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) bs • frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr bs.length • frame) := by
  have hpre := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsTo_len_le hpre
  have hbytes := linuxMemRel_ptsTo_bytes hpre
  have hpermRw := (linuxMemRel_ptsTo_canWrite_full hpre).1
  refine linuxMemRel_of_mem_same_perm (f := LinuxMemFrag.fragPtsTo addr (.own 1) bs • frame)
    (f' := LinuxMemFrag.fragPtsToUninit addr bs.length • frame)
    (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl m) rfl rfl ?_ hrel
  intro a c hc
  by_cases hIdx : (a - addr).toNat < bs.length
  · have hfrNone : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = _
          rw [hfa]
          simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]
          rfl)
        rcases cf with _ | ⟨dq2, _⟩ | _ <;>
          first | exact False.elim hbad
                | exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hbad.1.validN)
    have hnew : (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a =
        some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]
    change (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnew, hfrNone] at hc
    injection hc with hcEq
    subst hcEq
    have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
      rw [(BitVec.ofNat_toNat 64 (a - addr)).trans (BitVec.setWidth_eq _),
        BitVec.add_comm addr, BitVec.sub_add_cancel]
    have hnlf := (hbytes (a - addr).toNat hIdx).1
    rw [ha_eq] at hnlf
    exact ⟨hpermRw a hIdx, hnlf⟩
  · have hnewNone : (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]
    have holdNone : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]
    change (LinuxMemFrag.fragPtsToUninit addr bs.length).dataMem a • frame.dataMem a = some c at hc
    rw [hnewNone] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = some c
      rw [holdNone]
      exact hc)

/-- Dropping `(l.take n).length` elements from `l` is identical to `l.drop n`. -/
theorem list_drop_take_length {α : Type} (l : List α) (n : Nat) :
    l.drop (l.take n).length = l.drop n := by
  simp only [List.length_take]
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]

private theorem fs_lookupFd_eq_ok_of_fds {fs : FsState} {rawFd : BitVec 32} {desc : FdEntry}
    (hslt : rawFd.slt 0#32 = false) (hfds : fs.fds (rawFd.zeroExtend 64) = some desc) :
    fs.lookupFd rawFd = .ok (rawFd.zeroExtend 64, desc) := by
  obtain ⟨slot, ofd, hlook, _, _, hdesc⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt hfds
  simp [FsState.lookupFd, hlook, hdesc]

/-! ## 1. Process Termination (`exit` / `exit_group`) -/

/-- `exit` / `exit_group` (`AsmCore.execExit`): consumes `fragStdout outBs • fragStderr errBs •
    fragFsEntries dqFs entries` and terminates immediately with `.Exited (args.a0 &&& 0xff#64)`. -/
theorem linuxStep_exit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    {outBs errBs : List (BitVec 8)} {dqFs : Iris.DFrac}
    {entries : FsPath → Option FsEntry}
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := args.a0 &&& 0xff#64, signal := none,
               stdout := outBs, stderr := errBs, fs := fs }) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execExit) args
      (LinuxMemFrag.fragStdout outBs •
        (LinuxMemFrag.fragStderr errBs • LinuxMemFrag.fragFsEntries dqFs entries))
      onExit onOom post := by
  refine LinuxSyscallStep.ofDet fun m os _ _ hrel => ?_
  have hout := linuxMemRel_stdout_eq (linuxMemRel_mono_left hrel)
  have hrest := linuxMemRel_mono_right hrel
  have herr := linuxMemRel_stderr_eq (linuxMemRel_mono_left hrest)
  have hent := (linuxMemRel_fsEntries_eq (linuxMemRel_mono_right hrest)).2
  refine ⟨keepsFrozen_refl m, Or.inl ⟨ProcessOutcome.ofOsState (args.a0 &&& 0xff#64) os,
    Or.inl ⟨args.a0 &&& 0xff#64, rfl, rfl⟩, ?_⟩⟩
  unfold ProcessOutcome.ofOsState
  rw [hout, herr]
  exact hexit os.fs hent

/-! ## 2. Process & Thread Identity (`getpid` / `gettid`, `set_tid_address`) -/

/-- `getpid` / `gettid` (`AsmCore.execGetpid`): returns `SIM_TID = 1` without modifying memory
    or OS state. -/
theorem linuxStep_getpid {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execGetpid) args {}
      onExit onOom (fun ret f => ret = SIM_TID ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun _ _ _ _ => rfl

/-- `set_tid_address` (`AsmCore.execSetTidAddress`): returns `SIM_TID = 1` without modifying
    memory or OS state. -/
theorem linuxStep_set_tid_address {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execSetTidAddress) args {}
      onExit onOom (fun ret f => ret = SIM_TID ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun _ _ _ _ => rfl

/-! ## 3. Futex Private Wake (`futex`) -/

/-- `futex` (`AsmCore.execFutex`) with `FUTEX_WAKE` + `FUTEX_PRIVATE_FLAG` on a 4-byte-aligned
    user address (`args.a0.toNat + 4 ≤ env.cfg.vaLimit`) returns `0#64` without touching memory
    or OS state. -/
theorem linuxStep_futex_wake_private {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hop : (args.a1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAKE)
    (hpriv : (args.a1.truncate 32 &&& FUTEX_PRIVATE_FLAG) ≠ 0#32)
    (halign : args.a0.toNat % 4 = 0)
    (hva : args.a0.toNat + 4 ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execFutex) args {}
      onExit onOom (fun ret f => ret = 0#64 ∧ f = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold AsmCore.execFutex
  have hvaAbi : args.a0.toNat + 4 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; exact hva
  have hpb : (args.a1.truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) = true :=
    bne_iff_ne.mpr hpriv
  simp only [hop, halign, hvaAbi, hpb, bne_self_eq_false, decide_true, Bool.not_true,
    Bool.false_eq_true, Bool.true_or, ↓reduceIte]

/-! ## 4. Stdio `write` (`stdout` & `stderr`) -/

/-- Clamped `write` (`AsmCore.execWrite`) on `stdout` (`fd = 1`) for arbitrary buffer lengths:
    reads `n := min bufBs.length MAX_RW_COUNT` bytes from `fragPtsTo args.a1 dq bufBs` (any `dq`),
    appends `bufBs.take n` to `fragStdout`, and returns `BitVec.ofNat 64 n`. -/
theorem linuxStep_write_stdout_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dq : Iris.DFrac} {bufBs oldOut : List (BitVec 8)}
    (hfd : args.a0.truncate 32 = 1#32)
    (hcnt : args.a2.toNat = bufBs.length)
    (hzero : bufBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufBs.length MAX_RW_COUNT
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStdout oldOut)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 n ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
              LinuxMemFrag.fragStdout (oldOut ++ bufBs.take n)) := by
  intro n
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hBufRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsTo_len_le hBufRel
  have hcrFull := linuxMemRel_ptsTo_canRead hBufRel
  have hreadFull := linuxMemRel_ptsTo_readBytes hBufRel
  have hvaLe : args.a1.toNat + bufBs.length ≤ env.cfg.vaLimit := by
    cases bufBs with
    | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
    | cons _ _ => exact va_bound_of_canReadCore env.cfg.vaLimit_le hva (by simp) hlen64 hcrFull
  have hnLe : n ≤ bufBs.length := Nat.min_le_left _ _
  have hcrN : m.canRead args.a1 n = true := canRead_prefix hnLe hcrFull
  have hreadN : m.readBytes args.a1 n = bufBs.take n := by
    rw [readBytes_take_of_le m args.a1 n bufBs.length hnLe, hreadFull]
  have hopen : os.fs.isStdioClosed 1#64 = false :=
    linuxMemRel_stdout_open (linuxMemRel_mono_right hrel)
  obtain ⟨d1, hfd1, hkd1, hwr1⟩ := linuxMemRel_stdout_fd1 (linuxMemRel_mono_right hrel)
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stdout (linuxMemRel_mono_right hrel)
  have hslt : (1#32 : BitVec 32).slt 0#32 = false := by decide
  have h1eq : ((1#32 : BitVec 32).zeroExtend 64) = 1#64 := by decide
  obtain ⟨slot, ofd, hlook, hslot, _, hdesc⟩ :=
    fs_lookupFdSlot_eq_ok_of_fds hslt (h1eq.symm ▸ hfd1)
  rw [h1eq] at hlook hslot
  have hstream : os.fs.stdioOutputStream? 1#64 slot = some .stdout :=
    fs_stdioOutputStream_one hinv hopen hslot
  have hres : AsmCore.execWrite env.abi args m os =
      SyscallResult.retVal m
        (os.appendTrace (TraceEvent.ofBytes .stdout (bufBs.take n)))
        (BitVec.ofNat 64 n) := by
    unfold AsmCore.execWrite AsmCore.execWriteCommon
    have hnotgt : ¬ args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat := by
      rw [env.vaLimit_eq, hcnt]; omega
    have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
    simp only [hfd, hlook, hdesc, hkd1, hst, hwr1, hstream,
      show (FdKind.stdio == FdKind.oPath) = false from rfl,
      Bool.false_and, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hcz : (args.a2 == 0#64) = true
    · have ha2 : args.a2 = 0#64 := beq_iff_eq.mp hcz
      have hlen0 : bufBs.length = 0 := by rw [← hcnt, ha2]; rfl
      have hn0 : n = 0 := by dsimp only [n]; omega
      simp only [hcz, ↓reduceIte, hn0, List.take_zero, TraceEvent.ofBytes, List.map_nil,
        LinuxOsState.appendTrace, List.append_nil]
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte, hcnt]
      change (if m.canRead args.a1 n then
          SyscallResult.retVal m
            (os.appendTrace (TraceEvent.ofBytes .stdout (m.readBytes args.a1 n)))
            (BitVec.ofNat 64 n)
        else _) = _
      simp only [hcrN, hreadN, ↓reduceIte]
  rw [hres]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStdout (oldOut ++ bufBs.take n),
    ?_, rfl, rfl⟩
  intro frame hfr
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragStdout oldOut • (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • frame)) := by
    have heq :
        (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStdout oldOut) • frame =
        LinuxMemFrag.fragStdout oldOut • (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • frame) := by
      rw [Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo args.a1 dq bufBs), ← Iris.ORA.assoc]
    exact heq ▸ hfr
  have h2 := linuxMemRel_upd_stdout_append (bs := bufBs.take n) h1
  have heq2 :
      LinuxMemFrag.fragStdout (oldOut ++ bufBs.take n) •
          (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • frame) =
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
          LinuxMemFrag.fragStdout (oldOut ++ bufBs.take n)) • frame := by
    rw [Iris.ORA.assoc,
      Iris.ORA.comm (x := LinuxMemFrag.fragStdout (oldOut ++ bufBs.take n))
        (y := LinuxMemFrag.fragPtsTo args.a1 dq bufBs)]
  exact heq2 ▸ h2

/-- Unclamped `write` (`AsmCore.execWrite`) on `stdout` (`fd = 1`) when `bufBs.length ≤ MAX_RW_COUNT`:
    writes all of `bufBs` to `fragStdout` and returns `BitVec.ofNat 64 bufBs.length`. -/
theorem linuxStep_write_stdout {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dq : Iris.DFrac} {bufBs oldOut : List (BitVec 8)}
    (hfd : args.a0.truncate 32 = 1#32)
    (hcnt : args.a2.toNat = bufBs.length)
    (hmax : bufBs.length ≤ MAX_RW_COUNT)
    (hzero : bufBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStdout oldOut)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 bufBs.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStdout (oldOut ++ bufBs)) := by
  have hcl := linuxStep_write_stdout_clamped (env := env) (args := args)
    (onExit := onExit) (onOom := onOom) (dq := dq) (bufBs := bufBs) (oldOut := oldOut)
    hfd hcnt hzero
  dsimp only at hcl
  have hn : min bufBs.length MAX_RW_COUNT = bufBs.length := Nat.min_eq_left hmax
  rwa [hn, List.take_length] at hcl

/-- Clamped `write` (`AsmCore.execWrite`) on `stderr` (`fd = 2`) for arbitrary buffer lengths:
    reads `n := min bufBs.length MAX_RW_COUNT` bytes from `fragPtsTo args.a1 dq bufBs` (any `dq`),
    appends `bufBs.take n` to `fragStderr`, and returns `BitVec.ofNat 64 n`. -/
theorem linuxStep_write_stderr_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dq : Iris.DFrac} {bufBs oldErr : List (BitVec 8)}
    (hfd : args.a0.truncate 32 = 2#32)
    (hcnt : args.a2.toNat = bufBs.length)
    (hzero : bufBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufBs.length MAX_RW_COUNT
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStderr oldErr)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 n ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
              LinuxMemFrag.fragStderr (oldErr ++ bufBs.take n)) := by
  intro n
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hBufRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsTo_len_le hBufRel
  have hcrFull := linuxMemRel_ptsTo_canRead hBufRel
  have hreadFull := linuxMemRel_ptsTo_readBytes hBufRel
  have hvaLe : args.a1.toNat + bufBs.length ≤ env.cfg.vaLimit := by
    cases bufBs with
    | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
    | cons _ _ => exact va_bound_of_canReadCore env.cfg.vaLimit_le hva (by simp) hlen64 hcrFull
  have hnLe : n ≤ bufBs.length := Nat.min_le_left _ _
  have hcrN : m.canRead args.a1 n = true := canRead_prefix hnLe hcrFull
  have hreadN : m.readBytes args.a1 n = bufBs.take n := by
    rw [readBytes_take_of_le m args.a1 n bufBs.length hnLe, hreadFull]
  have hopen : os.fs.isStdioClosed 2#64 = false :=
    linuxMemRel_stderr_open (linuxMemRel_mono_right hrel)
  obtain ⟨d2, hfd2, hkd2, hwr2⟩ := linuxMemRel_stderr_fd2 (linuxMemRel_mono_right hrel)
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stderr (linuxMemRel_mono_right hrel)
  have hslt : (2#32 : BitVec 32).slt 0#32 = false := by decide
  have h2eq : ((2#32 : BitVec 32).zeroExtend 64) = 2#64 := by decide
  obtain ⟨slot, ofd, hlook, hslot, _, hdesc⟩ :=
    fs_lookupFdSlot_eq_ok_of_fds hslt (h2eq.symm ▸ hfd2)
  rw [h2eq] at hlook hslot
  have hstream : os.fs.stdioOutputStream? 2#64 slot = some .stderr :=
    fs_stdioOutputStream_two hinv hopen hslot
  have hres : AsmCore.execWrite env.abi args m os =
      SyscallResult.retVal m
        (os.appendTrace (TraceEvent.ofBytes .stderr (bufBs.take n)))
        (BitVec.ofNat 64 n) := by
    unfold AsmCore.execWrite AsmCore.execWriteCommon
    have hnotgt : ¬ args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat := by
      rw [env.vaLimit_eq, hcnt]; omega
    have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
    simp only [hfd, hlook, hdesc, hkd2, hst, hwr2, hstream,
      show (FdKind.stdio == FdKind.oPath) = false from rfl,
      Bool.false_and, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hcz : (args.a2 == 0#64) = true
    · have ha2 : args.a2 = 0#64 := beq_iff_eq.mp hcz
      have hlen0 : bufBs.length = 0 := by rw [← hcnt, ha2]; rfl
      have hn0 : n = 0 := by dsimp only [n]; omega
      simp only [hcz, ↓reduceIte, hn0, List.take_zero, TraceEvent.ofBytes, List.map_nil,
        LinuxOsState.appendTrace, List.append_nil]
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte, hcnt]
      change (if m.canRead args.a1 n then
          SyscallResult.retVal m
            (os.appendTrace (TraceEvent.ofBytes .stderr (m.readBytes args.a1 n)))
            (BitVec.ofNat 64 n)
        else _) = _
      simp only [hcrN, hreadN, ↓reduceIte]
  rw [hres]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStderr (oldErr ++ bufBs.take n),
    ?_, rfl, rfl⟩
  intro frame hfr
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragStderr oldErr • (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • frame)) := by
    have heq :
        (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStderr oldErr) • frame =
        LinuxMemFrag.fragStderr oldErr • (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • frame) := by
      rw [Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo args.a1 dq bufBs), ← Iris.ORA.assoc]
    exact heq ▸ hfr
  have h2 := linuxMemRel_upd_stderr_append (bs := bufBs.take n) h1
  have heq2 :
      LinuxMemFrag.fragStderr (oldErr ++ bufBs.take n) •
          (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • frame) =
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
          LinuxMemFrag.fragStderr (oldErr ++ bufBs.take n)) • frame := by
    rw [Iris.ORA.assoc,
      Iris.ORA.comm (x := LinuxMemFrag.fragStderr (oldErr ++ bufBs.take n))
        (y := LinuxMemFrag.fragPtsTo args.a1 dq bufBs)]
  exact heq2 ▸ h2

/-- Unclamped `write` (`AsmCore.execWrite`) on `stderr` (`fd = 2`) when `bufBs.length ≤ MAX_RW_COUNT`:
    writes all of `bufBs` to `fragStderr` and returns `BitVec.ofNat 64 bufBs.length`. -/
theorem linuxStep_write_stderr {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dq : Iris.DFrac} {bufBs oldErr : List (BitVec 8)}
    (hfd : args.a0.truncate 32 = 2#32)
    (hcnt : args.a2.toNat = bufBs.length)
    (hmax : bufBs.length ≤ MAX_RW_COUNT)
    (hzero : bufBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStderr oldErr)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 bufBs.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dq bufBs • LinuxMemFrag.fragStderr (oldErr ++ bufBs)) := by
  have hcl := linuxStep_write_stderr_clamped (env := env) (args := args)
    (onExit := onExit) (onOom := onOom) (dq := dq) (bufBs := bufBs) (oldErr := oldErr)
    hfd hcnt hzero
  dsimp only at hcl
  have hn : min bufBs.length MAX_RW_COUNT = bufBs.length := Nat.min_eq_left hmax
  rwa [hn, List.take_length] at hcl

/-! ## 5. Stdin `read` (`fd = 0`) -/

/-- Clamped `read` (`AsmCore.execRead`) on `stdin` (`fd = 0`) into an uninitialized writable
    buffer `fragPtsToUninit args.a1 bufLen`: reads `chunk := rem.take (min bufLen MAX_RW_COUNT)`
    bytes, initializes the prefix `fragPtsTo args.a1 (.own 1) chunk`, preserves the unwritten tail,
    advances `fragStdin` to `rem.drop chunk.length` (equal to `rem.drop n`), and returns
    `BitVec.ofNat 64 chunk.length`. -/
theorem linuxStep_read_stdin_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {rem : List (BitVec 8)} {bufLen : Nat}
    (hfd : args.a0.truncate 32 = 0#32)
    (hcnt : args.a2.toNat = bufLen)
    (hzero : bufLen = 0 → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufLen MAX_RW_COUNT
    let chunk := rem.take n
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragPtsToUninit args.a1 bufLen • LinuxMemFrag.fragStdin rem)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                  (bufLen - chunk.length) •
                LinuxMemFrag.fragStdin (rem.drop chunk.length))) := by
  intro n chunk
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have huRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsToUninit_len_le huRel
  have hcwFull := (linuxMemRel_ptsToUninit_canWrite huRel).2
  obtain ⟨pos, hfd0, hposEq, hq, hdrop⟩ := linuxMemRel_stdin_full (linuxMemRel_mono_right hrel)
  have hvaLe : args.a1.toNat + bufLen ≤ env.cfg.vaLimit := by
    by_cases hz : bufLen = 0
    · have h0 := hzero hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) hlen64 hcwFull
  have hchunkLe : chunk.length ≤ bufLen := by
    simp only [chunk, n, List.length_take]; omega
  have hcwChunk : m.canWrite args.a1 chunk.length = true := canWrite_prefix hchunkLe hcwFull
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : ((0#32 : BitVec 32).zeroExtend 64) = 0#64 := by decide
  have hlook0 : os.fs.lookupFd 0#32 = .ok (0#64, stdioStdinFd pos) := by
    have h := fs_lookupFd_eq_ok_of_fds hslt (h0eq.symm ▸ hfd0)
    rwa [h0eq] at h
  have hnotgt : ¬ args.a1.toNat + bufLen > env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; omega
  have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
  have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hsplitU : LinuxMemFrag.fragPtsToUninit args.a1 bufLen =
      LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
        LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
          (bufLen - chunk.length) := by
    have h := fragPtsToUninit_add_core (addr := args.a1) (m := chunk.length)
      (n := bufLen - chunk.length) (by omega)
    rwa [Nat.add_sub_of_le hchunkLe] at h
  by_cases hempty : (rem.isEmpty && decide (n > 0)) = true
  · have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
    have hchunkNil : chunk = [] := by simp [chunk, hremNil]
    have hres : AsmCore.execRead env.abi args m os = SyscallResult.retVal m os 0#64 := by
      unfold AsmCore.execRead
      simp only [hfd, hlook0, stdioStdinFd, FdAccessMode.canRead, hdir, hlf, hst, hcnt,
        show (FdKind.stdio == FdKind.oPath) = false from rfl,
        show (FdKind.stdio == FdKind.memfd) = false from rfl,
        hnotgt, decide_false, Bool.or_true, Bool.or_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hposEq, hdrop]
      change (if (rem.isEmpty && decide (n > 0)) = true then _ else _) = _
      simp only [hempty, ↓reduceIte, hq]
      have hcw0 : m.canWrite args.a1 0 = true := rfl
      simp only [hcw0, ↓reduceIte]
    rw [hres]
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
      LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
        (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
            (bufLen - chunk.length) •
          LinuxMemFrag.fragStdin (rem.drop chunk.length)),
      ?_, by simp [hchunkNil, SyscallResult.retVal], rfl⟩
    intro frame hfr
    have h1 : LinuxMemRel env.cfg m os
        (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
          (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
              (bufLen - chunk.length) •
            (LinuxMemFrag.fragStdin rem • frame))) := by
      have heq :
          (LinuxMemFrag.fragPtsToUninit args.a1 bufLen • LinuxMemFrag.fragStdin rem) • frame =
          LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
            (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                (bufLen - chunk.length) •
              (LinuxMemFrag.fragStdin rem • frame)) := by
        rw [hsplitU]; simp only [← Iris.ORA.assoc]
      exact heq ▸ hfr
    have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := chunk) h1
    rw [hchunkNil] at h2 ⊢
    simpa only [SyscallResult.retVal, Mem.writeBytes, List.length_nil, List.drop_zero, Iris.ORA.assoc] using h2
  · have hres : AsmCore.execRead env.abi args m os =
        SyscallResult.retVal
          (m.writeBytes args.a1 chunk)
          ((os.setFs ((os.fs.setStdinPos (pos + chunk.length)).setFd 0#64
            (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))
          (BitVec.ofNat 64 chunk.length) := by
      unfold AsmCore.execRead
      simp only [hfd, hlook0, stdioStdinFd, FdAccessMode.canRead, hdir, hlf, hst, hcnt,
        show (FdKind.stdio == FdKind.oPath) = false from rfl,
        show (FdKind.stdio == FdKind.memfd) = false from rfl,
        hnotgt, decide_false, Bool.or_true, Bool.or_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hposEq, hdrop]
      change (if (rem.isEmpty && decide (n > 0)) = true then _ else _) = _
      simp only [hempty]
      change (if m.canWrite args.a1 chunk.length then _ else _) = _
      simp only [hcwChunk, ↓reduceIte]
      rfl
    rw [hres]
    refine ⟨LinuxMem.writeBytes_keepsFrozen hcwChunk, rfl, rfl, rfl,
      LinuxMem.writeBytes_userVaMapped hva args.a1 chunk, hsig,
      LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
        (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
            (bufLen - chunk.length) •
          LinuxMemFrag.fragStdin (rem.drop chunk.length)),
      ?_, rfl, rfl⟩
    intro frame hfr
    let remU := LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
      (bufLen - chunk.length)
    have h1 : LinuxMemRel env.cfg m os
        (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
          (remU • (LinuxMemFrag.fragStdin rem • frame))) := by
      have heq :
          (LinuxMemFrag.fragPtsToUninit args.a1 bufLen • LinuxMemFrag.fragStdin rem) • frame =
          LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
            (remU • (LinuxMemFrag.fragStdin rem • frame)) := by
        rw [hsplitU]; simp only [← Iris.ORA.assoc]; rfl
      exact heq ▸ hfr
    have h2 := linuxMemRel_upd_uninit_writeBytes h1
    have h3 : LinuxMemRel env.cfg (m.writeBytes args.a1 chunk) os
        (LinuxMemFrag.fragStdin rem •
          (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remU • frame))) := by
      have heq :
          LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (remU • (LinuxMemFrag.fragStdin rem • frame)) =
          LinuxMemFrag.fragStdin rem •
              (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remU • frame)) := by
        have hcomm1 : remU • (LinuxMemFrag.fragStdin rem • frame) =
            LinuxMemFrag.fragStdin rem • (remU • frame) := by
          rw [Iris.ORA.assoc, Iris.ORA.comm (x := remU) (y := LinuxMemFrag.fragStdin rem),
            ← Iris.ORA.assoc]
        rw [hcomm1, Iris.ORA.assoc,
          Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk)
            (y := LinuxMemFrag.fragStdin rem),
          ← Iris.ORA.assoc]
      exact heq ▸ h2
    have hdrop' : os.fs.stdin.drop (pos + chunk.length) = rem.drop chunk.length := by
      rw [← List.drop_drop, hdrop]
    have h4 := linuxMemRel_upd_stdin_pos (chunk := chunk) (pos' := pos + chunk.length) hdrop' h3
    have heq4 :
        LinuxMemFrag.fragStdin (rem.drop chunk.length) •
            (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remU • frame)) =
        (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
            (remU • LinuxMemFrag.fragStdin (rem.drop chunk.length))) • frame := by
      have hcomm1 : LinuxMemFrag.fragStdin (rem.drop chunk.length) •
          (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remU • frame)) =
          LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
            (LinuxMemFrag.fragStdin (rem.drop chunk.length) • (remU • frame)) := by
        rw [Iris.ORA.assoc,
          Iris.ORA.comm (x := LinuxMemFrag.fragStdin (rem.drop chunk.length))
            (y := LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk),
          ← Iris.ORA.assoc]
      have hcomm2 : LinuxMemFrag.fragStdin (rem.drop chunk.length) • (remU • frame) =
          (remU • LinuxMemFrag.fragStdin (rem.drop chunk.length)) • frame := by
        rw [Iris.ORA.assoc,
          Iris.ORA.comm (x := LinuxMemFrag.fragStdin (rem.drop chunk.length)) (y := remU)]
      rw [hcomm1, hcomm2, Iris.ORA.assoc]
    exact heq4 ▸ h4

/-- Unclamped `read` (`AsmCore.execRead`) on `stdin` (`fd = 0`) into an uninitialized writable
    buffer when `bufLen ≤ MAX_RW_COUNT`. -/
theorem linuxStep_read_stdin {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {rem : List (BitVec 8)} {bufLen : Nat}
    (hfd : args.a0.truncate 32 = 0#32)
    (hcnt : args.a2.toNat = bufLen)
    (hmax : bufLen ≤ MAX_RW_COUNT)
    (hzero : bufLen = 0 → args.a1.toNat ≤ env.cfg.vaLimit) :
    let chunk := rem.take bufLen
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragPtsToUninit args.a1 bufLen • LinuxMemFrag.fragStdin rem)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                  (bufLen - chunk.length) •
                LinuxMemFrag.fragStdin (rem.drop chunk.length))) := by
  simpa only [Nat.min_eq_left hmax] using
    linuxStep_read_stdin_clamped (env := env) (args := args) (onExit := onExit) (onOom := onOom)
      (rem := rem) (bufLen := bufLen) hfd hcnt hzero

/-- Clamped `read` (`AsmCore.execRead`) on `stdin` (`fd = 0`) over an initialized exclusive
    writable buffer `fragPtsTo args.a1 (.own 1) oldBs` (`oldBs.length = args.a2.toNat`). -/
theorem linuxStep_read_stdin_ptsTo_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {oldBs rem : List (BitVec 8)}
    (hfd : args.a0.truncate 32 = 0#32)
    (hlen : oldBs.length = args.a2.toNat)
    (hzero : oldBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min oldBs.length MAX_RW_COUNT
    let chunk := rem.take n
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBs • LinuxMemFrag.fragStdin rem)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                  (oldBs.length - chunk.length) •
                LinuxMemFrag.fragStdin (rem.drop chunk.length))) := by
  intro n chunk
  have hcl := linuxStep_read_stdin_clamped (env := env) (args := args)
    (onExit := onExit) (onOom := onOom) (rem := rem) (bufLen := oldBs.length)
    hfd hlen.symm (fun h0 => hzero (List.eq_nil_of_length_eq_zero h0))
  intro m os hva hsig hrel
  have hrelU : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a1 oldBs.length • LinuxMemFrag.fragStdin rem) :=
    linuxMemRel_ptsTo_to_uninit hrel
  obtain ⟨htot, hstep⟩ := hcl m os hva hsig hrelU
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hfr, hout⟩ := hstep P hP
  refine ⟨r, hPr, hfr, ?_⟩
  rcases hout with h1 | h2 | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, fun frame hframe => ?_, hpost⟩)
    rw [← Iris.ORA.assoc] at hframe
    have hframeU := linuxMemRel_ptsTo_to_uninit hframe
    rw [Iris.ORA.assoc] at hframeU
    exact hupd frame hframeU

/-- Unclamped `read` (`AsmCore.execRead`) on `stdin` (`fd = 0`) over an initialized exclusive
    writable buffer `fragPtsTo args.a1 (.own 1) oldBs` when `oldBs.length ≤ MAX_RW_COUNT`. -/
theorem linuxStep_read_stdin_ptsTo {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {oldBs rem : List (BitVec 8)}
    (hfd : args.a0.truncate 32 = 0#32)
    (hlen : oldBs.length = args.a2.toNat)
    (hmax : oldBs.length ≤ MAX_RW_COUNT)
    (hzero : oldBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    let chunk := rem.take oldBs.length
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBs • LinuxMemFrag.fragStdin rem)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                  (oldBs.length - chunk.length) •
                LinuxMemFrag.fragStdin (rem.drop chunk.length))) := by
  simpa only [Nat.min_eq_left hmax] using
    linuxStep_read_stdin_ptsTo_clamped (env := env) (args := args)
      (onExit := onExit) (onOom := onOom) (oldBs := oldBs) (rem := rem) hfd hlen hzero

/-! ## 6. Regular-File `ioctl` (`-ENOTTY`) & Dynamic-FD `close` -/

/-- `ioctl` (`AsmCore.execIoctl`) on an open `.localFile` descriptor (`fragFdOwn fd dq entry`,
    any `dq`) with a terminal-only command (`isTtyOnlyIoctl (args.a1.truncate 32) = true`)
    returns `-ENOTTY` without modifying memory or descriptors. -/
theorem linuxStep_ioctl_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dq : Iris.DFrac} {entry : FdEntry}
    (hnonneg : (args.a0.truncate 32).slt 0#32 = false)
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (args.a1.truncate 32) = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execIoctl) args
      (LinuxMemFrag.fragFdOwn fd dq entry)
      onExit onOom
      (fun ret f => ret = -ENOTTY ∧ f = LinuxMemFrag.fragFdOwn fd dq entry) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsfd := (linuxMemRel_fd_eq_of_ne_stdio (by rw [hkind]; decide) hrel).2.2
  have hlook : os.fs.lookupFd (args.a0.truncate 32) = .ok (fd, entry) := by
    have h := fs_lookupFd_eq_ok_of_fds hnonneg (hfd.symm ▸ hsfd)
    rwa [hfd] at h
  have hnot_fioclex : (args.a1.truncate 32 == FIOCLEX_W32) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
  have hnot_fionclex : (args.a1.truncate 32 == FIONCLEX_W32) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
  have hnot_fionread : (args.a1.truncate 32 == FIONREAD_W32) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
  have hres : AsmCore.execIoctl env.abi args m os = SyscallResult.retVal m os (-ENOTTY) := by
    unfold AsmCore.execIoctl
    simp only [hlook, hkind, hnot_fioclex, hnot_fionclex, hnot_fionread, hcmd,
      show (FdKind.localFile == FdKind.oPath) = false from rfl,
      show (FdKind.localFile == FdKind.stdio) = false from rfl,
      show (FdKind.localFile != FdKind.localFile) = false from rfl,
      Bool.false_eq_true, Bool.or_false, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdOwn fd dq entry,
    fun _ h => h, rfl, rfl⟩

/-- `close` (`AsmCore.execClose`) on an exclusive open dynamic descriptor
    `fragFdOwn fd (.own 1) entry` (`3 ≤ fd.toNat < FsState.maxOpenFds`, `.localFile` or
    `.localDir`): closes the descriptor, returns `fragFdCredit 1`, and returns `0#64`. -/
theorem linuxStep_close {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {entry : FdEntry}
    (hnonneg : (args.a0.truncate 32).slt 0#32 = false)
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execClose) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) entry)
      onExit onOom
      (fun ret f => ret = 0#64 ∧ f = LinuxMemFrag.fragFdCredit 1) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsfd := (linuxMemRel_fd_eq_of_ne_stdio (by rcases hkind with hk | hk <;> (rw [hk]; decide)) hrel).2.2
  have hlook : os.fs.lookupFd (args.a0.truncate 32) = .ok (fd, entry) := by
    have h := fs_lookupFd_eq_ok_of_fds hnonneg (hfd.symm ▸ hsfd)
    rwa [hfd] at h
  have hres : AsmCore.execClose env.abi args m os =
      SyscallResult.retVal m (os.setFs (os.fs.setFd fd none)) 0#64 := by
    unfold AsmCore.execClose
    rw [hlook]
    have hcl : (os.fs.setFd fd none).closeStdio fd = os.fs.setFd fd none := by
      simp [FsState.closeStdio, ProcFsState.closeStdio, show ¬ fd.toNat < 3 by omega]
    rcases hkind with hk | hk <;> simp [hk, hcl]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, LinuxMemFrag.fragFdCredit 1,
    fun _ hfr => linuxMemRel_close_fd hrange hfr, rfl, rfl⟩

/-! ## 12. Interactive Channel-Observer Syscall Rules -/

private theorem bv3_bit0_zero {c : BitVec 3} (h : (c &&& 1#3) = 0#3) :
    c.toNat % 2 = 0 := by revert c h; decide
private theorem bv3_bit1_zero {c : BitVec 3} (h : (c &&& 2#3) = 0#3) :
    (c.toNat >>> 1) % 2 = 0 := by revert c h; decide
private theorem bv3_bit2_zero {c : BitVec 3} (h : (c &&& 4#3) = 0#3) :
    (c.toNat >>> 2) % 2 = 0 := by revert c h; decide

private theorem frag_rot3_in (a b c d : LinuxMemFrag) :
    (a • (b • c)) • d = c • (a • (b • d)) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, Iris.ORA.comm (x := c) (y := d),
      Iris.ORA.assoc (x := b) (y := d) (z := c),
      Iris.ORA.assoc (x := a) (y := b • d) (z := c),
      Iris.ORA.comm (x := a • (b • d)) (y := c)]

private theorem frag_rot3_out (a b c d : LinuxMemFrag) :
    c • (a • (b • d)) = (a • (b • c)) • d :=
  (frag_rot3_in a b c d).symm

private theorem frag_assoc4_in (a b c d e : LinuxMemFrag) :
    ((a • b) • (c • d)) • e = a • (b • (c • (d • e))) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem frag_assoc4_out (a b c d e : LinuxMemFrag) :
    a • (b • (c • (d • e))) = (a • (b • (c • d))) • e := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem frag_swap22 (a b c d e : LinuxMemFrag) :
    a • (b • (c • (d • e))) = c • (d • (a • (b • e))) := by
  rw [Iris.ORA.assoc (x := a) (y := b),
      Iris.ORA.assoc (x := c) (y := d),
      Iris.ORA.assoc (x := a • b) (y := c • d),
      Iris.ORA.comm (x := a • b) (y := c • d),
      ← Iris.ORA.assoc (x := c • d), ← Iris.ORA.assoc (x := c), ← Iris.ORA.assoc (x := a)]

/-- Clamped `write` (`AsmCore.execWrite`) on open `stdout` (`fd = 1`) in interactive channel mode:
    appends `bufBs.take n |>.map .stdoutByte` to `fragChannelTrace evs` and returns `n`. -/
theorem linuxStep_write_stdout_channel_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dq : Iris.DFrac} {pos : Nat} {bufBs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 1#32)
    (hcnt : args.a2.toNat = bufBs.length)
    (hopen : (closed &&& 2#3) = 0#3)
    (hzero : bufBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufBs.length MAX_RW_COUNT
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragChannelTrace evs))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 n ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                LinuxMemFrag.fragChannelTrace (evs ++ (bufBs.take n).map .stdoutByte))) := by
  intro n
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hBufRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsTo_len_le hBufRel
  have hcrFull := linuxMemRel_ptsTo_canRead hBufRel
  have hreadFull := linuxMemRel_ptsTo_readBytes hBufRel
  have hvaLe : args.a1.toNat + bufBs.length ≤ env.cfg.vaLimit := by
    cases bufBs with
    | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
    | cons _ _ => exact va_bound_of_canReadCore env.cfg.vaLimit_le hva (by simp) hlen64 hcrFull
  have hnLe : n ≤ bufBs.length := Nat.min_le_left _ _
  have hcrN : m.canRead args.a1 n = true := canRead_prefix hnLe hcrFull
  have hreadN : m.readBytes args.a1 n = bufBs.take n := by
    rw [readBytes_take_of_le m args.a1 n bufBs.length hnLe, hreadFull]
  have hsiRel := linuxMemRel_mono_left (linuxMemRel_mono_right hrel)
  have hclosed : os.fs.stdioClosed = closed :=
    (linuxMemRel_stdinInteractive_full hsiRel).2.2.2.1
  have hopen1 : os.fs.isStdioClosed 1#64 = false := by
    unfold FsState.stdioClosed at hclosed
    simp [FsState.isStdioClosed, ProcFsState.isStdioClosed, hclosed]; exact bv3_bit1_zero hopen
  obtain ⟨d1, hfd1, hkd1, hwr1⟩ :=
    (linuxMemRel_stdinInteractive_stdio12 hsiRel).1 hopen1
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stdinInteractive hsiRel
  have hslt : (1#32 : BitVec 32).slt 0#32 = false := by decide
  have h1eq : ((1#32 : BitVec 32).zeroExtend 64) = 1#64 := by decide
  obtain ⟨slot, ofd, hlook, hslot, _, hdesc⟩ :=
    fs_lookupFdSlot_eq_ok_of_fds hslt (h1eq.symm ▸ hfd1)
  rw [h1eq] at hlook hslot
  have hstream : os.fs.stdioOutputStream? 1#64 slot = some .stdout :=
    fs_stdioOutputStream_one hinv hopen1 hslot
  have hres : AsmCore.execWrite env.abi args m os =
      SyscallResult.retVal m
        (os.appendTrace (TraceEvent.ofBytes .stdout (bufBs.take n)))
        (BitVec.ofNat 64 n) := by
    unfold AsmCore.execWrite AsmCore.execWriteCommon
    have hnotgt : ¬ args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat := by
      rw [env.vaLimit_eq, hcnt]; omega
    have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
    simp only [hfd, hlook, hdesc, hkd1, hst, hwr1, hstream,
      show (FdKind.stdio == FdKind.oPath) = false from rfl,
      Bool.false_and, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hcz : (args.a2 == 0#64) = true
    · have ha2 : args.a2 = 0#64 := beq_iff_eq.mp hcz
      have hlen0 : bufBs.length = 0 := by rw [← hcnt, ha2]; rfl
      have hn0 : n = 0 := by dsimp only [n]; omega
      simp only [hcz, ↓reduceIte, hn0, List.take_zero, TraceEvent.ofBytes, List.map_nil,
        LinuxOsState.appendTrace, List.append_nil]
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte, hcnt]
      change (if m.canRead args.a1 n then
          SyscallResult.retVal m
            (os.appendTrace (TraceEvent.ofBytes .stdout (m.readBytes args.a1 n)))
            (BitVec.ofNat 64 n)
        else _) = _
      simp only [hcrN, hreadN, ↓reduceIte]
  rw [hres]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
        LinuxMemFrag.fragChannelTrace (evs ++ (bufBs.take n).map .stdoutByte)),
    ?_, rfl, rfl⟩
  intro frame hfr
  let f1 := LinuxMemFrag.fragPtsTo args.a1 dq bufBs
  let f2 := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes
  have hperm1 := frag_rot3_in f1 f2 (LinuxMemFrag.fragChannelTrace evs) frame
  have hperm2 := frag_rot3_out f1 f2 (LinuxMemFrag.fragChannelTrace (evs ++ (bufBs.take n).map .stdoutByte)) frame
  exact hperm2 ▸ linuxMemRel_upd_channel_stdout (bs := bufBs.take n) (hperm1 ▸ hfr)

/-- Clamped `write` (`AsmCore.execWrite`) on open `stderr` (`fd = 2`) in interactive channel mode:
    appends `bufBs.take n |>.map .stderrByte` to `fragChannelTrace evs` and returns `n`. -/
theorem linuxStep_write_stderr_channel_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {dq : Iris.DFrac} {pos : Nat} {bufBs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 2#32)
    (hcnt : args.a2.toNat = bufBs.length)
    (hopen : (closed &&& 4#3) = 0#3)
    (hzero : bufBs = [] → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufBs.length MAX_RW_COUNT
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragChannelTrace evs))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 n ∧
        f = LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                LinuxMemFrag.fragChannelTrace (evs ++ (bufBs.take n).map .stderrByte))) := by
  intro n
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hBufRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsTo_len_le hBufRel
  have hcrFull := linuxMemRel_ptsTo_canRead hBufRel
  have hreadFull := linuxMemRel_ptsTo_readBytes hBufRel
  have hvaLe : args.a1.toNat + bufBs.length ≤ env.cfg.vaLimit := by
    cases bufBs with
    | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
    | cons _ _ => exact va_bound_of_canReadCore env.cfg.vaLimit_le hva (by simp) hlen64 hcrFull
  have hnLe : n ≤ bufBs.length := Nat.min_le_left _ _
  have hcrN : m.canRead args.a1 n = true := canRead_prefix hnLe hcrFull
  have hreadN : m.readBytes args.a1 n = bufBs.take n := by
    rw [readBytes_take_of_le m args.a1 n bufBs.length hnLe, hreadFull]
  have hsiRel := linuxMemRel_mono_left (linuxMemRel_mono_right hrel)
  have hclosed : os.fs.stdioClosed = closed :=
    (linuxMemRel_stdinInteractive_full hsiRel).2.2.2.1
  have hopen2 : os.fs.isStdioClosed 2#64 = false := by
    unfold FsState.stdioClosed at hclosed
    simp [FsState.isStdioClosed, ProcFsState.isStdioClosed, hclosed]; exact bv3_bit2_zero hopen
  obtain ⟨d2, hfd2, hkd2, hwr2⟩ :=
    (linuxMemRel_stdinInteractive_stdio12 hsiRel).2.2.1 hopen2
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stdinInteractive hsiRel
  have hslt : (2#32 : BitVec 32).slt 0#32 = false := by decide
  have h2eq : ((2#32 : BitVec 32).zeroExtend 64) = 2#64 := by decide
  obtain ⟨slot, ofd, hlook, hslot, _, hdesc⟩ :=
    fs_lookupFdSlot_eq_ok_of_fds hslt (h2eq.symm ▸ hfd2)
  rw [h2eq] at hlook hslot
  have hstream : os.fs.stdioOutputStream? 2#64 slot = some .stderr :=
    fs_stdioOutputStream_two hinv hopen2 hslot
  have hres : AsmCore.execWrite env.abi args m os =
      SyscallResult.retVal m
        (os.appendTrace (TraceEvent.ofBytes .stderr (bufBs.take n)))
        (BitVec.ofNat 64 n) := by
    unfold AsmCore.execWrite AsmCore.execWriteCommon
    have hnotgt : ¬ args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat := by
      rw [env.vaLimit_eq, hcnt]; omega
    have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
    simp only [hfd, hlook, hdesc, hkd2, hst, hwr2, hstream,
      show (FdKind.stdio == FdKind.oPath) = false from rfl,
      Bool.false_and, Bool.not_true, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hcz : (args.a2 == 0#64) = true
    · have ha2 : args.a2 = 0#64 := beq_iff_eq.mp hcz
      have hlen0 : bufBs.length = 0 := by rw [← hcnt, ha2]; rfl
      have hn0 : n = 0 := by dsimp only [n]; omega
      simp only [hcz, ↓reduceIte, hn0, List.take_zero, TraceEvent.ofBytes, List.map_nil,
        LinuxOsState.appendTrace, List.append_nil]
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte, hcnt]
      change (if m.canRead args.a1 n then
          SyscallResult.retVal m
            (os.appendTrace (TraceEvent.ofBytes .stderr (m.readBytes args.a1 n)))
            (BitVec.ofNat 64 n)
        else _) = _
      simp only [hcrN, hreadN, ↓reduceIte]
  rw [hres]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragPtsTo args.a1 dq bufBs •
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
        LinuxMemFrag.fragChannelTrace (evs ++ (bufBs.take n).map .stderrByte)),
    ?_, rfl, rfl⟩
  intro frame hfr
  let f1 := LinuxMemFrag.fragPtsTo args.a1 dq bufBs
  let f2 := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes
  have hperm1 := frag_rot3_in f1 f2 (LinuxMemFrag.fragChannelTrace evs) frame
  have hperm2 := frag_rot3_out f1 f2 (LinuxMemFrag.fragChannelTrace (evs ++ (bufBs.take n).map .stderrByte)) frame
  exact hperm2 ▸ linuxMemRel_upd_channel_stderr (bs := bufBs.take n) (hperm1 ▸ hfr)

/-- Helper: reduce `AsmCore.execRead` on open `stdin` (`fd = 0`) to the 3 interactive branches. -/
private theorem execRead_stdin_interactive_branch
    {env : LinuxSyscallEnv} {args : SyscallArgs} {m : Memory} {os : LinuxOsState}
    {avail : List (BitVec 8)} {queue : List (List (BitVec 8))} {off0 pos bufLen : Nat}
    (hfd : args.a0.truncate 32 = 0#32)
    (hcnt : args.a2.toNat = bufLen)
    (hnotgt : ¬ args.a1.toNat + bufLen > env.abi.userVaLimit.toNat)
    (hfd0 : os.fs.fds 0#64 = some (stdioStdinFd off0))
    (hposEq : os.fs.stdinPos = pos)
    (hdrop : os.fs.stdin.drop pos = avail)
    (hq : os.fs.stdinQueue = queue) :
    let n := min bufLen MAX_RW_COUNT
    AsmCore.execRead env.abi args m os =
      if (avail.isEmpty && decide (n > 0)) = true then
        match (generalizing := false) queue with
        | nextChunk :: rest =>
          let chunk := nextChunk.take n
          if m.canWrite args.a1 chunk.length then
            let m' := m.writeBytes args.a1 chunk
            let newPos := pos + chunk.length
            let fs' := (os.fs.setStdinState (os.fs.stdin ++ nextChunk) rest newPos).setFd
              0#64 (some (stdioStdinFd newPos))
            SyscallResult.retVal m' ((os.setFs fs').appendTrace (TraceEvent.ofStdinBytes chunk))
              (BitVec.ofNat 64 chunk.length)
          else
            if (!m.canWrite args.a1 1) = true then SyscallResult.retVal m os EFAULT_RET
            else SyscallResult.trap m os "unmodeled partial-fault short read"
        | [] =>
          if m.canWrite args.a1 0 then
            SyscallResult.retVal m os 0#64
          else
            SyscallResult.retVal m os EFAULT_RET
      else
        let chunk := avail.take n
        if m.canWrite args.a1 chunk.length then
          let m' := m.writeBytes args.a1 chunk
          let newPos := pos + chunk.length
          let fs' := (os.fs.setStdinPos newPos).setFd 0#64 (some (stdioStdinFd newPos))
          SyscallResult.retVal m' ((os.setFs fs').appendTrace (TraceEvent.ofStdinBytes chunk))
            (BitVec.ofNat 64 chunk.length)
        else
          if (!m.canWrite args.a1 1) = true then SyscallResult.retVal m os EFAULT_RET
          else SyscallResult.trap m os "unmodeled partial-fault short read" := by
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : ((0#32 : BitVec 32).zeroExtend 64) = 0#64 := by decide
  have hlook0 : os.fs.lookupFd 0#32 = .ok (0#64, stdioStdinFd off0) := by
    have h := fs_lookupFd_eq_ok_of_fds hslt (h0eq.symm ▸ hfd0)
    rwa [h0eq] at h
  have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
  have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  unfold AsmCore.execRead
  simp only [hfd, hlook0, stdioStdinFd, FdAccessMode.canRead, hdir, hlf, hst, hcnt,
    show (FdKind.stdio == FdKind.oPath) = false from rfl,
    show (FdKind.stdio == FdKind.memfd) = false from rfl,
    hnotgt, decide_false, Bool.or_true, Bool.or_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hposEq, hdrop, hq]
  rfl

/-- Clamped interactive `read` (`AsmCore.execRead`) on open `stdin` (`fd = 0`):
    advances `(avail, queue)` via `interactiveReadStep avail queue n`, writes `chunk` into
    `args.a1`, appends `chunk.map .stdinByte` to `fragChannelTrace evs`, and returns
    `chunk.length`. -/
theorem linuxStep_read_stdin_interactive_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {bufLen : Nat} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hcnt : args.a2.toNat = bufLen)
    (hopen : (closed &&& 1#3) = 0#3)
    (hzero : bufLen = 0 → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufLen MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragPtsToUninit args.a1 bufLen •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragChannelTrace evs))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                  (bufLen - chunk.length) •
                (LinuxMemFrag.fragStdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes •
                  LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)))) := by
  intro n res chunk avail' queue'
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have huRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsToUninit_len_le huRel
  have hcwFull := (linuxMemRel_ptsToUninit_canWrite huRel).2
  have hsiRel := linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  obtain ⟨_, _, _, hcl, hfd0_imp, _, hposEq, hplen, hdrop, hq⟩ := hsiRel
  have hopen0 : os.fs.isStdioClosed 0#64 = false := by
    unfold FsState.stdioClosed at hcl
    simp [FsState.isStdioClosed, ProcFsState.isStdioClosed, hcl]; exact bv3_bit0_zero hopen
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hvaLe : args.a1.toNat + bufLen ≤ env.cfg.vaLimit := by
    by_cases hz : bufLen = 0
    · have h0 := hzero hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) hlen64 hcwFull
  have hnotgt : ¬ args.a1.toNat + bufLen > env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; omega
  have hbranch := execRead_stdin_interactive_branch (m := m) hfd hcnt hnotgt hfd0 hposEq hdrop hq
  dsimp only [] at hbranch
  have hchunkLe : chunk.length ≤ bufLen := by
    dsimp only [chunk, res, interactiveReadStep]
    by_cases he : (avail.isEmpty && decide (n > 0)) = true
    · simp only [he, ↓reduceIte]
      cases queue with
      | nil => simp only [List.length_nil, Nat.zero_le]
      | cons nc _ => simp only [List.length_take]; dsimp only [n]; omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_take]; dsimp only [n]; omega
  have hcwChunk : m.canWrite args.a1 chunk.length = true := canWrite_prefix hchunkLe hcwFull
  have hsplitU : LinuxMemFrag.fragPtsToUninit args.a1 bufLen =
      LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
        LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
          (bufLen - chunk.length) := by
    have h := fragPtsToUninit_add_core (addr := args.a1) (m := chunk.length)
      (n := bufLen - chunk.length) (by omega)
    rwa [Nat.add_sub_of_le hchunkLe] at h
  by_cases hempty : (avail.isEmpty && decide (n > 0)) = true
  · have hqSplit : queue = [] ∨ ∃ nc r, queue = nc :: r := by
      cases queue with
      | nil => exact Or.inl rfl
      | cons nc r => exact Or.inr ⟨nc, r, rfl⟩
    rcases hqSplit with hq_case | ⟨nextChunk, rest, hq_case⟩
    · have hresEq : res = ([], [], []) := by
        dsimp only [res, interactiveReadStep]; simp only [hempty, ↓reduceIte, hq_case]
      have hchunkNil : chunk = [] := congrArg Prod.fst hresEq
      have havail' : avail' = [] := congrArg (fun x => x.2.1) hresEq
      have hqueue' : queue' = [] := congrArg (fun x => x.2.2) hresEq
      have havailNil : avail = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hempty' : (avail.isEmpty && decide (min bufLen MAX_RW_COUNT > 0)) = true := hempty
      have hres : AsmCore.execRead env.abi args m os = SyscallResult.retVal m os 0#64 := by
        rw [hbranch]; simp only [hempty', ↓reduceIte, hq_case]; rfl
      rw [hres]
      have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 chunk.length := by
        rw [hchunkNil]; rfl
      refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
      intro frame hfr
      have h1 : LinuxMemRel env.cfg m os
          (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
            (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
                (bufLen - chunk.length) •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                (LinuxMemFrag.fragChannelTrace evs • frame)))) := by
        rw [hsplitU] at hfr
        exact (frag_assoc4_in _ _ _ _ _) ▸ hfr
      have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := chunk) h1
      rw [hchunkNil] at h2 ⊢
      rw [havail', hqueue']
      rw [havailNil, hq_case] at h2
      have hwbNil : m.writeBytes args.a1 [] = m := rfl
      rw [hwbNil] at h2
      have hperm :
          LinuxMemFrag.fragPtsTo args.a1 (.own 1) [] •
            (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                (bufLen - ([] : List (BitVec 8)).length) •
              (LinuxMemFrag.fragStdinInteractive pos [] [] kIn kOut kErr closed allBytes •
                (LinuxMemFrag.fragChannelTrace evs • frame))) =
          (LinuxMemFrag.fragPtsTo args.a1 (.own 1) [] •
            (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                (bufLen - ([] : List (BitVec 8)).length) •
              (LinuxMemFrag.fragStdinInteractive (pos + ([] : List (BitVec 8)).length) [] [] kIn kOut kErr closed allBytes •
                LinuxMemFrag.fragChannelTrace (evs ++ ([] : List (BitVec 8)).map .stdinByte)))) • frame := by
        simp only [List.length_nil, Nat.add_zero, List.map_nil, List.append_nil]
        exact frag_assoc4_out _ _ _ _ _
      exact hperm ▸ h2
    · have hresEq : res = (nextChunk.take n, nextChunk.drop (nextChunk.take n).length, rest) := by
        dsimp only [res, interactiveReadStep]; simp only [hempty, ↓reduceIte, hq_case]
      have hchunkEq : chunk = nextChunk.take n := congrArg Prod.fst hresEq
      have havail'Eq : avail' = nextChunk.drop chunk.length := by
        rw [hchunkEq]; exact congrArg (fun x => x.2.1) hresEq
      have hqueue'Eq : queue' = rest := congrArg (fun x => x.2.2) hresEq
      have havailNil : avail = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hposEqLen : pos = os.fs.stdin.length := by
        have hlenDrop : (os.fs.stdin.drop pos).length = 0 := by rw [hdrop, havailNil]; rfl
        rw [List.length_drop] at hlenDrop; omega
      have hempty' : (avail.isEmpty && decide (min bufLen MAX_RW_COUNT > 0)) = true := hempty
      have hres : AsmCore.execRead env.abi args m os =
          SyscallResult.retVal
            (m.writeBytes args.a1 chunk)
            ((os.setFs ((os.fs.setStdinState (os.fs.stdin ++ nextChunk) rest (pos + chunk.length)).setFd 0#64
              (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))
            (BitVec.ofNat 64 chunk.length) := by
        rw [hbranch]; simp only [hempty', ↓reduceIte, hq_case]
        change (if m.canWrite args.a1 (nextChunk.take n).length = true then _ else _) = _
        rw [← hchunkEq]; simp only [hcwChunk, ↓reduceIte]
      rw [hres]
      refine ⟨LinuxMem.writeBytes_keepsFrozen hcwChunk, rfl, rfl, rfl,
        LinuxMem.writeBytes_userVaMapped hva args.a1 chunk, hsig, _, ?_, rfl, rfl⟩
      intro frame hfr
      let remU := LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
        (bufLen - chunk.length)
      have h1 : LinuxMemRel env.cfg m os
          (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
            (remU • (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • frame)))) := by
        rw [hsplitU] at hfr
        exact (frag_assoc4_in _ _ _ _ _) ▸ hfr
      have h2 := linuxMemRel_upd_uninit_writeBytes h1
      have h3 : LinuxMemRel env.cfg (m.writeBytes args.a1 chunk) os
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            (LinuxMemFrag.fragChannelTrace evs •
              (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remU • frame)))) :=
        (frag_swap22 _ _ _ _ _) ▸ h2
      have hplen' : pos + chunk.length ≤ (os.fs.stdin ++ nextChunk).length := by
        rw [List.length_append, hposEqLen, hchunkEq, List.length_take]; omega
      have hdrop' : (os.fs.stdin ++ nextChunk).drop (pos + chunk.length) = avail' := by
        rw [hposEqLen, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
          List.nil_append, Nat.add_sub_cancel_left, havail'Eq]
      have h4 := linuxMemRel_upd_stdinInteractive_read
        (stdin' := os.fs.stdin ++ nextChunk) (queue' := rest) (chunk := chunk)
        (pos' := pos + chunk.length) hopen0 hplen' hdrop' h3
        (by
          unfold FsState.allStdin
          have hq' : os.fs.kernel.stdinQueue = nextChunk :: rest := hq.trans hq_case
          rw [hq']
          exact List.append_assoc os.fs.kernel.stdin nextChunk rest.flatten)
      rw [hqueue'Eq]
      exact (frag_assoc4_out _ _ _ _ _) ▸ (frag_swap22 _ _ _ _ _) ▸ h4
  · have hresEq : res = (avail.take n, avail.drop (avail.take n).length, queue) := by
      dsimp only [res, interactiveReadStep]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    have hchunkEq : chunk = avail.take n := congrArg Prod.fst hresEq
    have havail'Eq : avail' = avail.drop chunk.length := by
      rw [hchunkEq]; exact congrArg (fun x => x.2.1) hresEq
    have hqueue'Eq : queue' = queue := congrArg (fun x => x.2.2) hresEq
    have hempty' : ¬ (avail.isEmpty && decide (min bufLen MAX_RW_COUNT > 0)) = true := hempty
    have hres : AsmCore.execRead env.abi args m os =
        SyscallResult.retVal
          (m.writeBytes args.a1 chunk)
          ((os.setFs ((os.fs.setStdinPos (pos + chunk.length)).setFd 0#64
            (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))
          (BitVec.ofNat 64 chunk.length) := by
      rw [hbranch]; simp only [hempty', Bool.false_eq_true, ↓reduceIte]
      change (if m.canWrite args.a1 (avail.take n).length = true then _ else _) = _
      rw [← hchunkEq]; simp only [hcwChunk, ↓reduceIte]
    rw [hres]
    refine ⟨LinuxMem.writeBytes_keepsFrozen hcwChunk, rfl, rfl, rfl,
      LinuxMem.writeBytes_userVaMapped hva args.a1 chunk, hsig, _, ?_, rfl, rfl⟩
    intro frame hfr
    let remU := LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
      (bufLen - chunk.length)
    have h1 : LinuxMemRel env.cfg m os
        (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
          (remU • (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            (LinuxMemFrag.fragChannelTrace evs • frame)))) := by
      rw [hsplitU] at hfr
      exact (frag_assoc4_in _ _ _ _ _) ▸ hfr
    have h2 := linuxMemRel_upd_uninit_writeBytes h1
    have h3 : LinuxMemRel env.cfg (m.writeBytes args.a1 chunk) os
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          (LinuxMemFrag.fragChannelTrace evs •
            (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remU • frame)))) :=
      (frag_swap22 _ _ _ _ _) ▸ h2
    have hplen' : pos + chunk.length ≤ os.fs.stdin.length := by
      have hlenAv : avail.length = os.fs.stdin.length - pos := by rw [← hdrop, List.length_drop]
      rw [hchunkEq, List.length_take]; omega
    have hdrop' : os.fs.stdin.drop (pos + chunk.length) = avail' := by
      rw [← List.drop_drop, hdrop, havail'Eq]
    have h4 := linuxMemRel_upd_stdinInteractive_read
      (stdin' := os.fs.stdin) (queue' := queue) (chunk := chunk)
      (pos' := pos + chunk.length) hopen0 hplen' hdrop' h3
      (by
        unfold FsState.allStdin
        have hq' : os.fs.kernel.stdinQueue = queue := hq
        rw [hq']; rfl)
    have hfsEq : os.fs.setStdinState os.fs.stdin queue (pos + chunk.length) =
        os.fs.setStdinPos (pos + chunk.length) := by
      unfold FsState.setStdinState FsState.setStdinPos
      have hq' : os.fs.kernel.stdinQueue = queue := hq
      rw [← hq']; rfl
    rw [hfsEq] at h4
    rw [hqueue'Eq]
    exact (frag_assoc4_out _ _ _ _ _) ▸ (frag_swap22 _ _ _ _ _) ▸ h4

/-! ## 13. `sched_yield` & `prctl` (`PR_SET_VMA` / `PR_SET_VMA_ANON_NAME`) -/

/-- `sched_yield` (`AsmCore.execSchedYield`): voluntary scheduler hint that returns `0#64`
    without modifying memory or OS state. -/
theorem linuxStep_sched_yield {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop} :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execSchedYield) args {}
      onExit onOom (fun ret f => ret = 0#64 ∧ f = {}) :=
  LinuxSyscallStep.ofPureRet fun _ _ _ _ => rfl

/-- `prctl(PR_SET_VMA, subop, ...)` with any `subop ≠ PR_SET_VMA_ANON_NAME`: returns `-EINVAL`
    without modifying memory or OS state. -/
theorem linuxStep_prctl_set_vma_invalid_subop {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hopt : args.a0.truncate 32 = PR_SET_VMA)
    (hsub : args.a1 ≠ PR_SET_VMA_ANON_NAME) :
    LinuxSyscallStep env AsmCore.execPrctlRel args {} onExit onOom
      (fun ret f => ret = -EINVAL ∧ f = {}) := by
  intro m os hva hsig _
  have hne : (args.a1 != PR_SET_VMA_ANON_NAME) = true := bne_iff_ne.mpr hsub
  have heq : ∀ P, AsmCore.execPrctlRel env.abi args m os P ↔ P (SyscallResult.retVal m os (-EINVAL)) := by
    intro P; unfold AsmCore.execPrctlRel
    simp only [hopt, hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨SyscallResult.retVal m os (-EINVAL), fun P hP => (heq P).mpr hP⟩, fun P hP => ?_⟩
  exact ⟨SyscallResult.retVal m os (-EINVAL), (heq P).mp hP, keepsFrozen_refl m,
    Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, {}, fun _ h => h, rfl, rfl⟩)⟩

private theorem readAnonVmaNameAux_of_bytes {m : Memory} {base : BitVec 64}
    {name rest : List (BitVec 8)}
    (hbytes : ∀ (i : Nat) (hi : i < (name ++ 0#8 :: rest).length),
      m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      m.read8 (base + BitVec.ofNat 64 i) = (name ++ 0#8 :: rest)[i]'hi ∧
      (m.perm (base + BitVec.ofNat 64 i)).r = true)
    (hnul : ∀ b ∈ name, b ≠ 0#8)
    (k : Nat) (hk : k ≤ name.length) (fuel : Nat) (hfuel : name.length - k < fuel)
    (acc : List (BitVec 8)) :
    readAnonVmaNameAux m (base + BitVec.ofNat 64 k) fuel acc = .ok (acc.reverse ++ name.drop k) := by
  induction hrem : name.length - k generalizing k fuel acc with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hk_eq : k = name.length := by omega
      subst hk_eq
      have hlt : name.length < (name ++ 0#8 :: rest).length := by simp
      have hb := hbytes name.length hlt
      have hr8 : m.read8 (base + BitVec.ofNat 64 name.length) = 0#8 := by
        simpa [List.getElem_append_right] using hb.2.1
      have hall_r : m.allPerm (·.r) (base + BitVec.ofNat 64 name.length) 1 = true := by
        simp [Mem.allPerm, hb.2.2]
      have hcr : m.canRead (base + BitVec.ofNat 64 name.length) 1 = true := by
        have hmr : m.allMetaReadable (base + BitVec.ofNat 64 name.length) 1 = true :=
          LinuxMem.allMetaReadable_of_pointwise fun j hj => by
            have : j = 0 := by omega
            subst this; simpa using hb.1
        simp [Mem.canRead, hall_r, hmr]
      simp [readAnonVmaNameAux, hall_r, hcr, hr8]
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hk_lt : k < name.length := by omega
      have hlt : k < (name ++ 0#8 :: rest).length := by simp; omega
      have hb := hbytes k hlt
      have hr8 : m.read8 (base + BitVec.ofNat 64 k) = name[k]'hk_lt := by
        simpa [List.getElem_append_left hk_lt] using hb.2.1
      have hall_r : m.allPerm (·.r) (base + BitVec.ofNat 64 k) 1 = true := by
        simp [Mem.allPerm, hb.2.2]
      have hcr : m.canRead (base + BitVec.ofNat 64 k) 1 = true := by
        have hmr : m.allMetaReadable (base + BitVec.ofNat 64 k) 1 = true :=
          LinuxMem.allMetaReadable_of_pointwise fun j hj => by
            have : j = 0 := by omega
            subst this; simpa using hb.1
        simp [Mem.canRead, hall_r, hmr]
      have hb_ne : (name[k]'hk_lt == 0#8) = false :=
        beq_eq_false_iff_ne.mpr (hnul _ (List.getElem_mem hk_lt))
      have hnext : base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      simp only [readAnonVmaNameAux, hall_r, hcr, hr8, hb_ne, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hnext]
      rw [ih (k + 1) (by omega) fuel' (by omega) ((name[k]'hk_lt) :: acc) (by omega)]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk_lt]

private theorem prctl_checkRange_step {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {m : Memory} {os : LinuxOsState}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hva : UserVaMappedCore env.cfg.vaLimit m)
    (hsig : SigStateInvCore os)
    (hpg : args.a2.toNat % 4096 = 0)
    (hlim : args.a2.toNat + (args.a3.toNat + 4095) / 4096 * 4096 ≤ env.cfg.vaLimit)
    (hmapped : args.a3 ≠ 0#64 →
      m.allPerm (fun p => !p.frozen) args.a2 ((args.a3.toNat + 4095) / 4096 * 4096) = true ∧
      m.allPerm (·.mapped) args.a2 ((args.a3.toNat + 4095) / 4096 * 4096) = true) :
    let size := (args.a3.toNat + 4095) / 4096 * 4096
    let addr := args.a2
    let checkRange := fun (post : SyscallResult → Prop) =>
      if args.a2.toNat % 4096 != 0 || !decide (args.a3.toNat ≤ 2 ^ 64 - 4096) ||
          !decide (args.a2.toNat + size < 2 ^ 64) then
        post (SyscallResult.retVal m os (-EINVAL))
      else if args.a3.toNat == 0 then
        post (SyscallResult.retVal m os 0#64) ∨
        post (SyscallResult.retVal m os (-EINVAL))
      else if !decide (addr.toNat + size ≤ env.abi.userVaLimit.toNat) then
        post (SyscallResult.trap m os "prctl PR_SET_VMA_ANON_NAME range exceeds user VA space")
      else if !m.allPerm (fun p => !p.frozen) addr size then
        post (SyscallResult.trap m os "prctl PR_SET_VMA_ANON_NAME on frozen memory")
      else if !m.allPerm (·.mapped) addr size then
        if m.canMap addr size then
          post (SyscallResult.retVal m os (-ENOMEM)) ∨
          post (SyscallResult.retVal m os (-EINVAL))
        else
          post (SyscallResult.trap m os "prctl PR_SET_VMA_ANON_NAME on partially mapped range")
      else if !m.allAnon addr size then
        post (SyscallResult.retVal m os (-EBADF)) ∨
        post (SyscallResult.retVal m os (-EINVAL))
      else
        post (SyscallResult.retVal m os 0#64) ∨
        post (SyscallResult.retVal m os (-EINVAL)) ∨
        post (SyscallResult.retVal m os (-ENOMEM)) ∨
        post (SyscallResult.retVal m os (-EAGAIN))
    (∃ r, ∀ P, P r → checkRange P) ∧
    (∀ P, checkRange P → ∃ r, P r ∧ LinuxSyscallOutcomeOk env m os fPre onExit onOom
      (fun ret f => (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -EAGAIN ∨ ret = -EBADF) ∧
        f = fPre) r) := by
  intro size addr checkRange
  have hlim48 := env.cfg.vaLimit_le
  have hle_sz : args.a3.toNat ≤ size := by dsimp only [size]; omega
  have hlen_le : args.a3.toNat ≤ 2 ^ 64 - 4096 := by omega
  have hsum_lt64 : args.a2.toNat + size < 2 ^ 64 := by omega
  have hlim_abi : addr.toNat + size ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; exact hlim
  have hcond0 : (args.a2.toNat % 4096 != 0 || !decide (args.a3.toNat ≤ 2 ^ 64 - 4096) ||
      !decide (args.a2.toNat + size < 2 ^ 64)) = false := by
    rw [decide_eq_true hlen_le, decide_eq_true hsum_lt64]; simp [hpg]
  have hok : ∀ ret : BitVec 64,
      (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -EAGAIN ∨ ret = -EBADF) →
      LinuxSyscallOutcomeOk env m os fPre onExit onOom
        (fun r f => (r = 0#64 ∨ r = -EINVAL ∨ r = -ENOMEM ∨ r = -EAGAIN ∨ r = -EBADF) ∧ f = fPre)
        (SyscallResult.retVal m os ret) :=
    fun ret hret => ⟨keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre,
      fun _ h => h, hret, rfl⟩)⟩
  by_cases hz : args.a3 = 0#64
  · have hz_b : (args.a3.toNat == 0) = true := by rw [hz]; decide
    have hcr : ∀ P, checkRange P ↔
        (P (SyscallResult.retVal m os 0#64) ∨ P (SyscallResult.retVal m os (-EINVAL))) := fun P => by
      dsimp only [checkRange]
      simp only [hcond0, hz_b, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨SyscallResult.retVal m os 0#64, fun P hP => (hcr P).mpr (Or.inl hP)⟩, fun P hP => ?_⟩
    rcases (hcr P).mp hP with h0 | he
    · exact ⟨_, h0, hok 0#64 (Or.inl rfl)⟩
    · exact ⟨_, he, hok (-EINVAL) (Or.inr (Or.inl rfl))⟩
  · have hz_b : (args.a3.toNat == 0) = false := beq_eq_false_iff_ne.mpr (fun h => hz (BitVec.eq_of_toNat_eq h))
    obtain ⟨hnf, hmp⟩ := hmapped hz
    change m.allPerm (fun p => !p.frozen) addr size = true at hnf
    change m.allPerm (·.mapped) addr size = true at hmp
    by_cases han : m.allAnon addr size = true
    · have hcr : ∀ P, checkRange P ↔
          (P (SyscallResult.retVal m os 0#64) ∨ P (SyscallResult.retVal m os (-EINVAL)) ∨
           P (SyscallResult.retVal m os (-ENOMEM)) ∨ P (SyscallResult.retVal m os (-EAGAIN))) := fun P => by
        dsimp only [checkRange]
        simp only [hcond0, hz_b, decide_eq_true hlim_abi, hnf, hmp, han,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨SyscallResult.retVal m os 0#64, fun P hP => (hcr P).mpr (Or.inl hP)⟩, fun P hP => ?_⟩
      rcases (hcr P).mp hP with h0 | he | hm | ha
      · exact ⟨_, h0, hok 0#64 (Or.inl rfl)⟩
      · exact ⟨_, he, hok (-EINVAL) (Or.inr (Or.inl rfl))⟩
      · exact ⟨_, hm, hok (-ENOMEM) (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨_, ha, hok (-EAGAIN) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · have han_f : m.allAnon addr size = false := Bool.eq_false_iff.mpr han
      have hcr : ∀ P, checkRange P ↔
          (P (SyscallResult.retVal m os (-EBADF)) ∨ P (SyscallResult.retVal m os (-EINVAL))) := fun P => by
        dsimp only [checkRange]
        simp only [hcond0, hz_b, decide_eq_true hlim_abi, hnf, hmp, han_f,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨SyscallResult.retVal m os (-EBADF), fun P hP => (hcr P).mpr (Or.inl hP)⟩, fun P hP => ?_⟩
      rcases (hcr P).mp hP with hb | he
      · exact ⟨_, hb, hok (-EBADF) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      · exact ⟨_, he, hok (-EINVAL) (Or.inr (Or.inl rfl))⟩

/-- `prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, addr, len, NULL)` (`AsmCore.execPrctlRel`): clears the
    anonymous VMA name on any owned non-frozen mapped region `f` (or `{}` when `len = 0`), leaving
    memory and OS state unchanged and returning one of `{0, -EINVAL, -ENOMEM, -EAGAIN, -EBADF}`. -/
theorem linuxStep_prctl_set_vma_anon_name_clear {env : LinuxSyscallEnv} {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hopt : args.a0.truncate 32 = PR_SET_VMA)
    (hsub : args.a1 = PR_SET_VMA_ANON_NAME)
    (hnull : args.a4 = 0#64)
    (hpg : args.a2.toNat % 4096 = 0)
    (hlim : args.a2.toNat + (args.a3.toNat + 4095) / 4096 * 4096 ≤ env.cfg.vaLimit)
    (hmapped : ∀ m os, LinuxMemRel env.cfg m os f → args.a3 ≠ 0#64 →
      m.allPerm (fun p => !p.frozen) args.a2 ((args.a3.toNat + 4095) / 4096 * 4096) = true ∧
      m.allPerm (·.mapped) args.a2 ((args.a3.toNat + 4095) / 4096 * 4096) = true) :
    LinuxSyscallStep env AsmCore.execPrctlRel args f onExit onOom
      (fun ret fPost =>
        (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -EAGAIN ∨ ret = -EBADF) ∧
        fPost = f) := by
  intro m os hva hsig hrel
  have heq : ∀ P, AsmCore.execPrctlRel env.abi args m os P ↔ _ := fun P => by
    unfold AsmCore.execPrctlRel
    simp only [hopt, hsub, hnull, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact Iff.rfl
  obtain ⟨⟨r0, htot⟩, hsafe⟩ := prctl_checkRange_step (fPre := f) hva hsig hpg hlim (hmapped m os hrel)
  exact ⟨⟨r0, fun P hP => (heq P).mpr (htot P hP)⟩, fun P hP => hsafe P ((heq P).mp hP)⟩

/-- `prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, addr, len, namePtr)` (`AsmCore.execPrctlRel`) with a
    readable NUL-terminated user string `name ++ 0#8 :: rest` (`name.length < ANON_VMA_NAME_MAX_LEN`)
    at `args.a4` (any `dq`, including `.discard` for `.rodata` string literals): preserves
    `f • fragPtsTo args.a4 dq (name ++ 0#8 :: rest)` and returns one of
    `{0, -EINVAL, -ENOMEM, -EAGAIN, -EBADF}`. -/
theorem linuxStep_prctl_set_vma_anon_name_set {env : LinuxSyscallEnv} {args : SyscallArgs}
    {f : LinuxMemFrag} {dq : Iris.DFrac} {name rest : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hopt : args.a0.truncate 32 = PR_SET_VMA)
    (hsub : args.a1 = PR_SET_VMA_ANON_NAME)
    (hnonnull : args.a4 ≠ 0#64)
    (hlen_name : name.length < ANON_VMA_NAME_MAX_LEN)
    (hnul : ∀ b ∈ name, b ≠ 0#8)
    (hpg : args.a2.toNat % 4096 = 0)
    (hlim : args.a2.toNat + (args.a3.toNat + 4095) / 4096 * 4096 ≤ env.cfg.vaLimit)
    (hmapped : ∀ m os, LinuxMemRel env.cfg m os f → args.a3 ≠ 0#64 →
      m.allPerm (fun p => !p.frozen) args.a2 ((args.a3.toNat + 4095) / 4096 * 4096) = true ∧
      m.allPerm (·.mapped) args.a2 ((args.a3.toNat + 4095) / 4096 * 4096) = true) :
    let fPre := f • LinuxMemFrag.fragPtsTo args.a4 dq (name ++ 0#8 :: rest)
    LinuxSyscallStep env AsmCore.execPrctlRel args fPre onExit onOom
      (fun ret fPost =>
        (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -EAGAIN ∨ ret = -EBADF) ∧
        fPost = fPre) := by
  intro fPre m os hva hsig hrel
  have hread : readAnonVmaNameAux m args.a4 ANON_VMA_NAME_MAX_LEN [] = .ok name := by
    have h0 := readAnonVmaNameAux_of_bytes
      (linuxMemRel_ptsTo_bytes (linuxMemRel_mono_right hrel)) hnul 0 (Nat.zero_le _)
      ANON_VMA_NAME_MAX_LEN (by omega) []
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.reverse_nil, List.nil_append,
      List.drop_zero] using h0
  have hnn_b : (args.a4 == 0#64) = false := beq_eq_false_iff_ne.mpr hnonnull
  by_cases hvalid : name.all isValidAnonVmaNameChar = true
  · have hstep := prctl_checkRange_step (env := env) (args := args) (fPre := fPre)
      (onExit := onExit) (onOom := onOom) hva hsig hpg hlim
      (hmapped m os (linuxMemRel_mono_left hrel))
    have heq : ∀ P, AsmCore.execPrctlRel env.abi args m os P ↔ _ := fun P => by
      unfold AsmCore.execPrctlRel
      simp only [hopt, hsub, hnn_b, hread, hvalid, bne_self_eq_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact Iff.rfl
    obtain ⟨⟨r0, htot⟩, hsafe⟩ := hstep
    refine ⟨⟨r0, fun P hP => (heq P).mpr (Or.inl (htot P hP))⟩, fun P hP => ?_⟩
    rcases (heq P).mp hP with hcr | hnomem
    · exact hsafe P hcr
    · exact ⟨SyscallResult.retVal m os (-ENOMEM), hnomem, keepsFrozen_refl m,
        Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h,
          Or.inr (Or.inr (Or.inl rfl)), rfl⟩)⟩
  · have hinv : name.all isValidAnonVmaNameChar = false := Bool.eq_false_iff.mpr hvalid
    have heq : ∀ P, AsmCore.execPrctlRel env.abi args m os P ↔
        P (SyscallResult.retVal m os (-EINVAL)) ∨ P (SyscallResult.retVal m os (-ENOMEM)) := fun P => by
      unfold AsmCore.execPrctlRel
      simp only [hopt, hsub, hnn_b, hread, hinv, bne_self_eq_false, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨SyscallResult.retVal m os (-EINVAL), fun P hP => (heq P).mpr (Or.inl hP)⟩, fun P hP => ?_⟩
    rcases (heq P).mp hP with hinval | hnomem
    · exact ⟨SyscallResult.retVal m os (-EINVAL), hinval, keepsFrozen_refl m,
        Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, Or.inr (Or.inl rfl), rfl⟩)⟩
    · exact ⟨SyscallResult.retVal m os (-ENOMEM), hnomem, keepsFrozen_refl m,
        Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h,
          Or.inr (Or.inr (Or.inl rfl)), rfl⟩)⟩

end AtomSep
