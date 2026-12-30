/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Fcntl
public import AsmCore.Syscalls.Fs.Ioctl
public import AsmCore.Syscalls.Fs.Open
public import AsmCore.Syscalls.Fs.ReadWrite
public import AsmCore.Syscalls.Fs.ReadWritev
public import AsmCore.Syscalls.Fs.Stat
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallFsDefsCore
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelFileSyscallsCore
import ProofLib.Core.ModelOracleSyscallsCore

/-!
# Architecture-Neutral Interactive `.stdio` & Vectored `readv` Syscall Soundness (`ProofLib.Core.ModelInteractiveSyscallsCore`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Proves `LinuxSyscallStep` soundness over `LinuxMemFrag` / `LinuxMemRel` in
  interactive standard-channel mode (`fragStdinInteractive` + `fragChannelTrace`) for:
  1. `ioctl` on `.stdio` (`TIOCGWINSZ`, `TCGETS` on `.tty`; `-ENOTTY` on `.pipe`/`.regFile`),
  2. `fstat` on `.stdio` (`.pipe`/`.tty` via `encodeGenericStdioStat`; `.regFile` via `encodeStat`),
  3. `lseek` on `.stdio` (`-ESPIPE` on `.pipe`/`.tty`; forward in-bounds seek on `.regFile`),
  4. `close` on `.stdio` (`fd = 0`, `fd ∈ {1, 2}`, and dup'd `fd ≥ 3`),
  5. `fcntl` `F_DUPFD` / `F_DUPFD_CLOEXEC` on `stdin` (`fd = 0`),
  6. `read` on dup'd `.stdio` `stdin` (`fd ≥ 3`) and 2-segment `readv` on `stdin` (`fd = 0`),
     dup'd `stdin` (`fd ≥ 3`), and `.localFile`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## Private Bit-Mask & Fragment Helpers -/

theorem bv3_bit_zero_isStdioClosed_false {closed : BitVec 3} {fd : BitVec 64}
    (hfd : fd = 0#64 ∨ fd = 1#64 ∨ fd = 2#64)
    (hopen : (closed &&& (1#3 <<< fd.toNat)) = 0#3) :
    (decide (fd.toNat < 3) && (((closed.toNat >>> fd.toNat) &&& 1) == 1)) = false := by
  have h0 : ∀ c : BitVec 3, (c &&& (1#3 <<< (0#64 : BitVec 64).toNat)) = 0#3 →
      (decide ((0#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) = false := by
    decide
  have h1 : ∀ c : BitVec 3, (c &&& (1#3 <<< (1#64 : BitVec 64).toNat)) = 0#3 →
      (decide ((1#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) = false := by
    decide
  have h2 : ∀ c : BitVec 3, (c &&& (1#3 <<< (2#64 : BitVec 64).toNat)) = 0#3 →
      (decide ((2#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) = false := by
    decide
  rcases hfd with rfl | rfl | rfl
  · exact h0 closed hopen
  · exact h1 closed hopen
  · exact h2 closed hopen

theorem slt_zero32_false_of_ze64 {a0 fd : BitVec 64}
    (hfd : (a0.truncate 32).zeroExtend 64 = fd) (hlt : fd.toNat < 2 ^ 31) :
    (a0.truncate 32).slt 0#32 = false := by
  have hto : (a0.truncate 32).toNat = fd.toNat := by
    have hv := congrArg BitVec.toNat hfd
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.truncate] at hv
    have hlt32 : a0.toNat % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt32] at hv
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using hv
  have h31 : (a0.truncate 32).toNat < 2 ^ 31 := hto ▸ hlt
  rw [BitVec.slt, decide_eq_false_iff_not]
  have hi : (a0.truncate 32).toInt = ((a0.truncate 32).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [show 2 * (a0.truncate 32).toNat < 2 ^ 32 by omega, ↓reduceIte]
  rw [hi]; change ¬ (((a0.truncate 32).toNat : Int) < 0); omega

private theorem not_clex_of_isTtyOnlyIoctl {cmd : BitVec 32} (h : isTtyOnlyIoctl cmd = true) :
    (cmd == FIOCLEX_W32 || cmd == FIONCLEX_W32) = false := by
  unfold isTtyOnlyIoctl at h
  cases h1 : (cmd == FIOCLEX_W32) <;> cases h2 : (cmd == FIONCLEX_W32) <;> simp_all

private theorem frag_swap22 (a b c d e : LinuxMemFrag) :
    a • (b • (c • (d • e))) = c • (d • (a • (b • e))) := by
  rw [Iris.ORA.assoc (x := a) (y := b),
      Iris.ORA.assoc (x := c) (y := d),
      Iris.ORA.assoc (x := a • b) (y := c • d),
      Iris.ORA.comm (x := a • b) (y := c • d),
      ← Iris.ORA.assoc (x := c • d), ← Iris.ORA.assoc (x := c), ← Iris.ORA.assoc (x := a)]

private theorem frag_assoc3_in (a b c d : LinuxMemFrag) :
    (a • (b • c)) • d = a • (b • (c • d)) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem frag_assoc4_in (a b c d e : LinuxMemFrag) :
    ((a • b) • (c • d)) • e = a • (b • (c • (d • e))) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem frag_assoc4_out (a b c d e : LinuxMemFrag) :
    a • (b • (c • (d • e))) = (a • (b • (c • d))) • e := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem frag_pull3_in (a b c d : LinuxMemFrag) :
    (a • (b • c)) • d = c • (a • (b • d)) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, Iris.ORA.comm (x := c) (y := d),
      Iris.ORA.assoc (x := b) (y := d) (z := c),
      Iris.ORA.assoc (x := a) (y := b • d) (z := c),
      Iris.ORA.comm (x := a • (b • d)) (y := c)]

private theorem fs_lookupFd_eq_ok_of_fds {fs : FsState} {rawFd : BitVec 32} {fd : BitVec 64}
    {desc : FdEntry} (hfd : rawFd.zeroExtend 64 = fd) (hslt : rawFd.slt 0#32 = false)
    (hfds : fs.fds fd = some desc) :
    fs.lookupFd rawFd = .ok (fd, desc) := by
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt (hfd ▸ hfds)
  simp only [FsState.lookupFd, hlu, hfd, hof]

private theorem isStdioClosed_eq_false_of_mask {fs : FsState} {closed : BitVec 3} {fd : BitVec 64}
    (hcl : fs.stdioClosed = closed) (hfd : fd = 0#64 ∨ fd = 1#64 ∨ fd = 2#64)
    (hopen : (closed &&& (1#3 <<< fd.toNat)) = 0#3) :
    fs.isStdioClosed fd = false := by
  simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
  change (decide (fd.toNat < 3) && (((fs.stdioClosed.toNat >>> fd.toNat) &&& 1) == 1)) = false
  rw [hcl]
  exact bv3_bit_zero_isStdioClosed_false hfd hopen

private theorem stdioKindOf_eq {fs : FsState} {fd : BitVec 64} {desc : FdEntry}
    {kIn kOut kErr : StdioKind}
    (hkIn : fs.stdinKind = kIn) (hkOut : fs.stdoutKind = kOut) (hkErr : fs.stderrKind = kErr) :
    fs.stdioKindOf fd desc = if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut := by
  change (if desc.accMode.canRead then fs.stdinKind else if fd == 2#64 then fs.stderrKind else fs.stdoutKind) = _
  rw [hkIn, hkOut, hkErr]

private theorem stdioKindOf_read_eq {fs : FsState} {fd : BitVec 64} {desc : FdEntry}
    {kIn : StdioKind} (hread : desc.accMode.canRead = true) (hkIn : fs.stdinKind = kIn) :
    fs.stdioKindOf fd desc = kIn := by
  change (if desc.accMode.canRead then fs.stdinKind else if fd == 2#64 then fs.stderrKind else fs.stdoutKind) = kIn
  simp [hread, hkIn]

private theorem freeDynamicFds_setFd_some_existing {fs : FsState} (hinv : FsOfdInv fs)
    {fd : BitVec 64} {e : FdEntry} (hfd : fs.fds fd = some e) (d : FdEntry)
    (hinv' : FsOfdInv (fs.setFd fd (some d))) :
    freeDynamicFds (fs.setFd fd (some d)) = freeDynamicFds fs := by
  unfold freeDynamicFds
  refine List.countP_congr fun i _ => ?_
  by_cases he : BitVec.ofNat 64 (i + 3) = fd
  · rw [he, fs_fds_setFd_self, hfd]; rfl
  · rw [fs_fds_setFd_eq_none_iff_ne hinv he (some d) hinv']

private theorem fs_fds_setFd_stdio_preserve_some {fs : FsState} (hinv : FsOfdInv fs)
    {fd k : BitVec 64} {e d dk : FdEntry}
    (hfd : fs.fds fd = some e)
    (hd_eq : d = { e with offset := d.offset, cloexec := d.cloexec })
    (hdk : fs.fds k = some dk) :
    ∃ dk', (fs.setFd fd (some d)).fds k = some dk' ∧ dk'.kind = dk.kind ∧ dk'.accMode = dk.accMode := by
  by_cases hk : k = fd
  · subst hk
    rw [hfd] at hdk; cases hdk
    exact ⟨d, fs_fds_setFd_self fs k (some d), by rw [hd_eq], by rw [hd_eq]⟩
  · have hrel := fs_fds_setFd_stdio_read_entryRel hinv hk hfd hd_eq (fdsEntryRel_of_eq hdk)
    obtain ⟨off', hoff'⟩ := fdsEntryRel_exists_offset hrel
    exact ⟨{ dk with offset := off' }, hoff', rfl, rfl⟩

private theorem fsViewRel_setFs_congr {os : LinuxOsState} {fs' : FsState}
    {o : Option (Iris.DFrac × Iris.Agree (DiscreteVal FsView))}
    (htree : fs'.tree = os.fs.tree) (hcwd : fs'.cwd = os.fs.cwd) (humask : fs'.umask = os.fs.umask)
    (h : DfracAgreePredOptRel (FsViewRel os) o) :
    DfracAgreePredOptRel (FsViewRel (os.setFs fs')) o := by
  have hent : fs'.entries = os.fs.entries := by
    funext p; change fs'.tree.entries p = os.fs.tree.entries p; rw [htree]
  have heq : FsViewRel (os.setFs fs') = FsViewRel os := by
    funext v; cases v <;> simp [FsViewRel, LinuxOsState.setFs, hent, htree, hcwd, humask]
  rwa [heq]

private theorem fs_fds_setFd_stdio_preserve_none {fs : FsState} (hinv : FsOfdInv fs)
    {fd k : BitVec 64} {e : FdEntry} (hfd : fs.fds fd = some e) (d : FdEntry)
    (hnone : fs.fds k = none) :
    (fs.setFd fd (some d)).fds k = none := by
  by_cases hk : k = fd
  · subst hk; rw [hfd] at hnone; cases hnone
  · exact fs_fds_setFd_none_of_none_ne hinv hk (some d) hnone

private theorem fs_fds_setFd_stdio_zero_of_ne {fs : FsState}
    {fd : BitVec 64} {e d : FdEntry} {off0 : Nat}
    (hne : (0#64 : BitVec 64) ≠ fd)
    (hfd : fs.fds fd = some e)
    (hd_eq : d = { e with offset := d.offset, cloexec := d.cloexec })
    (h0 : fs.fds 0#64 = some (stdioStdinFd off0)) :
    ∃ off', (off' = off0 ∨ off' = d.offset) ∧
      (fs.setFd fd (some d)).fds 0#64 = some (stdioStdinFd off') := by
  cases hs : fs.proc.fds fd with
  | none => simp [FsState.fds, hs] at hfd
  | some slot =>
    unfold FsState.fds at hfd h0
    rw [hs] at hfd
    cases hs0 : fs.proc.fds 0#64 with
    | none => simp [hs0] at h0
    | some slot0 =>
      rw [hs0] at h0
      cases ho : fs.kernel.ofds slot.ofd with
      | none => simp [ho] at hfd
      | some ofd =>
        simp only [ho, Option.bind_some, Option.map_some, Option.some.injEq] at hfd
        by_cases hoid : slot0.ofd = slot.ofd
        · simp only [hoid, ho, Option.bind_some, Option.map_some, Option.some.injEq] at h0
          refine ⟨d.offset, Or.inr rfl, ?_⟩
          simp only [FsState.setFd, hs, KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
            beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hs0, hoid,
            beq_self_eq_true, Option.bind_some, Option.map_some, Option.some.injEq]
          cases e; cases d; cases ofd; cases slot; cases slot0
          simp_all [FdEntry.ofSlotOfd, FdEntry.toOfd, stdioStdinFd]
        · refine ⟨off0, Or.inl rfl, ?_⟩
          simp only [FsState.setFd, hs, KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
            beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hs0,
            Option.bind_some, beq_eq_false_iff_ne.mpr hoid]
          simpa only [Option.bind_some] using h0

private theorem frame_fds_none_of_own_left {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {fd : BitVec 64} {desc : FdEntry} {frame : LinuxMemFrag}
    (hne0 : fd ≠ 0#64) (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame)) :
    frame.os.fds fd = none := by
  cases hff : frame.os.fds fd with
  | none => rfl
  | some p2 =>
    have hfrag : (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds fd = some (.own 1, Iris.toAgree ⟨desc⟩) := by
      simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0]
    obtain ⟨_, hdq_op, _⟩ := hrel.2.2.2.2.2.1.2 fd _ (by
      change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds fd • frame.os.fds fd = _
      rw [hfrag, hff]; rfl)
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p2.1 hdq_op.validN)

private theorem frag_pull3_out (a b c d : LinuxMemFrag) :
    c • (a • (b • d)) = (a • (b • c)) • d :=
  (frag_pull3_in a b c d).symm

private theorem allStdin_length_of_stdinInteractive
    {os : LinuxOsState} {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))}
    (hplen : pos ≤ os.fs.stdin.length)
    (hdrop : os.fs.stdin.drop pos = avail)
    (hq : os.fs.stdinQueue = queue) :
    os.fs.allStdin.length = pos + avail.length + queue.flatten.length := by
  change (os.fs.stdin ++ os.fs.stdinQueue.flatten).length = _
  rw [List.length_append, hq]
  have hlenAv : avail.length = os.fs.stdin.length - pos := by rw [← hdrop, List.length_drop]
  omega

private theorem length_encodeGenericStdioStat (k : StdioKind) :
    (encodeGenericStdioStat k).length = 128 := by
  cases k <;> simp [encodeGenericStdioStat, leBytes64, leBytes32]

private theorem allStdin_drop_eq_avail_append
    {os : LinuxOsState} {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))}
    (hplen : pos ≤ os.fs.stdin.length)
    (hdrop : os.fs.stdin.drop pos = avail)
    (hq : os.fs.stdinQueue = queue) :
    os.fs.allStdin.drop pos = avail ++ queue.flatten := by
  change (os.fs.stdin ++ os.fs.stdinQueue.flatten).drop pos = _
  rw [List.drop_append_of_le_length hplen, hdrop, hq]

/-! ## 1. `ioctl` on `.stdio` (`AsmCore.execIoctl`) -/

/-- Terminal-only `ioctl` (`isTtyOnlyIoctl cmd = true`, e.g. `TIOCGWINSZ`, `TCGETS`) on open
    `stdin` (`fd = 0`) when `kIn` is `.pipe` or `.regFile` returns `-ENOTTY`. -/
theorem linuxStep_ioctl_stdio_non_tty_0 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hnot_tty : kIn = .pipe ∨ kIn = .regFile)
    (hcmd : isTtyOnlyIoctl (args.a1.truncate 32) = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execIoctl) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = -ENOTTY ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hnot_clex := not_clex_of_isTtyOnlyIoctl hcmd
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = kIn :=
    stdioKindOf_read_eq rfl hkIn
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have heq : execIoctl env.abi args m os = SyscallResult.retVal m os (-ENOTTY) := by
    unfold execIoctl
    simp only [hfd, hlu, hnot_clex, hkind0, hst,
      show (FdKind.stdio == .oPath) = false from rfl, hcmd, hsk, Bool.false_eq_true, ↓reduceIte]
    rcases hnot_tty with rfl | rfl <;> rfl
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, rfl, rfl⟩

/-- `ioctl(0, TIOCGWINSZ, arg)` on open `.tty` `stdin` (`fd = 0`) into uninitialized
    `fragPtsToUninit args.a2 8`: writes `w.toBytes` for the terminal's configured `w : TtyWinsize`
    (`w.toBytes.length = 8`) and returns `0#64`. -/
theorem linuxStep_ioctl_stdio_tty_winsize_0 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hcmd : args.a1.truncate 32 = TIOCGWINSZ_W32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execIoctl) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes •
        LinuxMemFrag.fragPtsToUninit args.a2 8)
      onExit onOom
      (fun ret f => ∃ w : TtyWinsize, ret = 0#64 ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes •
          LinuxMemFrag.fragPtsTo args.a2 (.own 1) w.toBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left hrel)
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hcw := (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_right hrel)).2
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hnot_clex : (TIOCGWINSZ_W32 == FIOCLEX_W32 || TIOCGWINSZ_W32 == FIONCLEX_W32) = false := by decide
  have histty : isTtyOnlyIoctl TIOCGWINSZ_W32 = true := by decide
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = .tty :=
    stdioKindOf_read_eq rfl hkIn
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hva8 : args.a2.toNat + 8 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (by omega) (by omega) hcw
  have hnw8 : decide (args.a2.toNat + 8 ≤ env.abi.userVaLimit.toNat) = true := decide_eq_true hva8
  have hlenWs : os.fs.ttyWinsize.toBytes.length = 8 := rfl
  have heq : execIoctl env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 os.fs.ttyWinsize.toBytes) os 0#64 := by
    unfold execIoctl
    simp only [hfd, hlu, hcmd, hnot_clex, hkind0, hst,
      show (FdKind.stdio == .oPath) = false from rfl, histty, hsk,
      beq_self_eq_true, hlenWs, hnw8, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  have hcw' : m.canWrite args.a2 os.fs.ttyWinsize.toBytes.length = true := hcw
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcw', rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a2 os.fs.ttyWinsize.toBytes, hsig, _, ?_,
    os.fs.ttyWinsize, rfl, rfl⟩
  intro frame hfr
  rw [Iris.ORA.comm (x := LinuxMemFrag.fragStdinInteractive _ _ _ _ _ _ _ _), ← Iris.ORA.assoc] at hfr
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := os.fs.ttyWinsize.toBytes) hfr
  rwa [Iris.ORA.assoc, Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo _ _ _)] at h2

private theorem ttyTermios_toBytes_length (t : TtyTermios) : t.toBytes.length = 36 := by
  simp only [TtyTermios.toBytes, List.length_append, List.length_cons, List.length_nil,
    Vector.length_toList]

/-- `ioctl(0, TCGETS, arg)` on open `.tty` `stdin` (`fd = 0`) into uninitialized
    `fragPtsToUninit args.a2 36`: writes `t.toBytes` for the terminal's configured `t : TtyTermios`
    (`t.toBytes.length = 36`) and returns `0#64`. -/
theorem linuxStep_ioctl_stdio_tty_tcgets_0 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hcmd : args.a1.truncate 32 = TCGETS_W32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execIoctl) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes •
        LinuxMemFrag.fragPtsToUninit args.a2 36)
      onExit onOom
      (fun ret f => ∃ t : TtyTermios, ret = 0#64 ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes •
          LinuxMemFrag.fragPtsTo args.a2 (.own 1) t.toBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left hrel)
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hcw := (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_right hrel)).2
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hnot_clex : (TCGETS_W32 == FIOCLEX_W32 || TCGETS_W32 == FIONCLEX_W32) = false := by decide
  have histty : isTtyOnlyIoctl TCGETS_W32 = true := by decide
  have hnot_ws : (TCGETS_W32 == TIOCGWINSZ_W32) = false := by decide
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = .tty :=
    stdioKindOf_read_eq rfl hkIn
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hva36 : args.a2.toNat + 36 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (by omega) (by omega) hcw
  have hnw36 : decide (args.a2.toNat + 36 ≤ env.abi.userVaLimit.toNat) = true := decide_eq_true hva36
  have heq : execIoctl env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 os.fs.ttyTermios.toBytes) os 0#64 := by
    unfold execIoctl
    simp only [hfd, hlu, hcmd, hnot_clex, hkind0, hst,
      show (FdKind.stdio == .oPath) = false from rfl, histty, hsk,
      hnot_ws, beq_self_eq_true, ttyTermios_toBytes_length, hnw36, hcw, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  have hlenT : os.fs.ttyTermios.toBytes.length = 36 := ttyTermios_toBytes_length os.fs.ttyTermios
  generalize htb : os.fs.ttyTermios.toBytes = tb at hlenT ⊢
  have hcw' : m.canWrite args.a2 tb.length = true := by rw [hlenT]; exact hcw
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcw', rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a2 tb, hsig,
    LinuxMemFrag.fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes •
      LinuxMemFrag.fragPtsTo args.a2 (.own 1) tb, ?_,
    os.fs.ttyTermios, rfl, by rw [htb]⟩
  intro frame hfr
  rw [Iris.ORA.comm (x := LinuxMemFrag.fragStdinInteractive _ _ _ _ _ _ _ _), ← Iris.ORA.assoc] at hfr
  have hfr' : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a2 tb.length •
        (LinuxMemFrag.fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes • frame)) := by
    rw [hlenT]; exact hfr
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := tb) hfr'
  rwa [Iris.ORA.assoc, Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo _ _ _)] at h2

/-- Terminal-only `ioctl` (`isTtyOnlyIoctl cmd = true`) on an open `.stdio` descriptor `fd ≥ 1`
    (`fd = 1`, `fd = 2`, or a dup'd `.stdio` `fd ≥ 3`) whose `StdioKind` is `.pipe` or `.regFile`
    returns `-ENOTTY`. -/
theorem linuxStep_ioctl_stdio_non_tty_fd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hnot_tty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .regFile)
    (hcmd : isTtyOnlyIoctl (args.a1.truncate 32) = true) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execIoctl) args
      (LinuxMemFrag.fragFdOwn fd dq desc •
        LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = -ENOTTY ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc •
          LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, _, _, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full (linuxMemRel_mono_right hrel)
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hnot_clex := not_clex_of_isTtyOnlyIoctl hcmd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } =
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) :=
    stdioKindOf_eq hkIn hkOut hkErr
  have heq : execIoctl env.abi args m os = SyscallResult.retVal m os (-ENOTTY) := by
    rw [hkind] at hsk
    unfold execIoctl
    simp only [hlu, hkind, hnot_clex,
      show (FdKind.stdio == .oPath) = false from rfl, show (FdKind.stdio == .stdio) = true from rfl,
      hcmd, hsk, Bool.false_eq_true, ↓reduceIte]
    rcases hnot_tty with h | h <;> rw [h]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, rfl, rfl⟩

/-- `ioctl(fd, TIOCGWINSZ, arg)` on an open `.tty` `.stdio` descriptor `fd ≥ 1` into uninitialized
    `fragPtsToUninit args.a2 8`: writes `w.toBytes` for the terminal's configured `w : TtyWinsize`
    (`w.toBytes.length = 8`) and returns `0#64`. -/
theorem linuxStep_ioctl_stdio_tty_winsize_fd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (htty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (hcmd : args.a1.truncate 32 = TIOCGWINSZ_W32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execIoctl) args
      (LinuxMemFrag.fragFdOwn fd dq desc •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragPtsToUninit args.a2 8))
      onExit onOom
      (fun ret f => ∃ w : TtyWinsize, ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            LinuxMemFrag.fragPtsTo args.a2 (.own 1) w.toBytes)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, _, _, _, _, _, _, _⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have huRel := linuxMemRel_mono_right (linuxMemRel_mono_right hrel)
  have hcw := (linuxMemRel_ptsToUninit_canWrite huRel).2
  have hlen64 := linuxMemRel_ptsToUninit_len_le huRel
  have hvaLe : args.a2.toNat + 8 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (by omega) hlen64 hcw
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } = .tty :=
    (stdioKindOf_eq hkIn hkOut hkErr).trans htty
  have heq : execIoctl env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 os.fs.ttyWinsize.toBytes) os 0#64 := by
    rw [hkind] at hsk
    unfold execIoctl
    have hnot_clex : (TIOCGWINSZ_W32 == FIOCLEX_W32 || TIOCGWINSZ_W32 == FIONCLEX_W32) = false := by decide
    have histty : isTtyOnlyIoctl TIOCGWINSZ_W32 = true := by decide
    have hlenWs0 : os.fs.ttyWinsize.toBytes.length = 8 := rfl
    simp only [hcmd, hlu, hkind, hnot_clex,
      show (FdKind.stdio == .oPath) = false from rfl, show (FdKind.stdio == .stdio) = true from rfl,
      histty, hsk, beq_self_eq_true, hlenWs0, hvaLe, decide_true, hcw, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  have hlenWs : os.fs.ttyWinsize.toBytes.length = 8 := rfl
  have hcwWs : m.canWrite args.a2 os.fs.ttyWinsize.toBytes.length = true := by rw [hlenWs]; exact hcw
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcwWs, rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a2 os.fs.ttyWinsize.toBytes, hsig, _, ?_,
    os.fs.ttyWinsize, rfl, rfl⟩
  intro frame hfr
  have h1 := frag_pull3_in (LinuxMemFrag.fragFdOwn fd dq desc)
    (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (LinuxMemFrag.fragPtsToUninit args.a2 8) frame ▸ hfr
  have h1' : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a2 os.fs.ttyWinsize.toBytes.length •
        (LinuxMemFrag.fragFdOwn fd dq desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes • frame))) := by
    rw [hlenWs]; exact h1
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := os.fs.ttyWinsize.toBytes) h1'
  exact frag_pull3_out (LinuxMemFrag.fragFdOwn fd dq desc)
    (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (LinuxMemFrag.fragPtsTo args.a2 (.own 1) os.fs.ttyWinsize.toBytes) frame ▸ h2

/-- `ioctl(fd, TCGETS, arg)` on an open `.tty` `.stdio` descriptor `fd ≥ 1` into uninitialized
    `fragPtsToUninit args.a2 36`: writes 36-byte `t.toBytes` for the terminal's configured
    `t : TtyTermios` and returns `0#64`. -/
theorem linuxStep_ioctl_stdio_tty_tcgets_fd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (htty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (hcmd : args.a1.truncate 32 = TCGETS_W32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execIoctl) args
      (LinuxMemFrag.fragFdOwn fd dq desc •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragPtsToUninit args.a2 36))
      onExit onOom
      (fun ret f => ∃ t : TtyTermios, ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            LinuxMemFrag.fragPtsTo args.a2 (.own 1) t.toBytes)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, _, _, _, _, _, _, _⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have huRel := linuxMemRel_mono_right (linuxMemRel_mono_right hrel)
  have hcw := (linuxMemRel_ptsToUninit_canWrite huRel).2
  have hlen64 := linuxMemRel_ptsToUninit_len_le huRel
  have hvaLe : args.a2.toNat + 36 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (by omega) hlen64 hcw
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } = .tty :=
    (stdioKindOf_eq hkIn hkOut hkErr).trans htty
  have heq : execIoctl env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a2 os.fs.ttyTermios.toBytes) os 0#64 := by
    rw [hkind] at hsk
    unfold execIoctl
    have hnot_clex : (TCGETS_W32 == FIOCLEX_W32 || TCGETS_W32 == FIONCLEX_W32) = false := by decide
    have histty : isTtyOnlyIoctl TCGETS_W32 = true := by decide
    have hnot_ws : (TCGETS_W32 == TIOCGWINSZ_W32) = false := by decide
    simp only [hcmd, hlu, hkind, hnot_clex,
      show (FdKind.stdio == .oPath) = false from rfl, show (FdKind.stdio == .stdio) = true from rfl,
      histty, hsk, hnot_ws, beq_self_eq_true, ttyTermios_toBytes_length, hvaLe, decide_true, hcw,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  have hlenT : os.fs.ttyTermios.toBytes.length = 36 := ttyTermios_toBytes_length os.fs.ttyTermios
  generalize htb : os.fs.ttyTermios.toBytes = tb at hlenT ⊢
  have hcwT : m.canWrite args.a2 tb.length = true := by rw [hlenT]; exact hcw
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcwT, rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a2 tb, hsig,
    LinuxMemFrag.fragFdOwn fd dq desc •
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
        LinuxMemFrag.fragPtsTo args.a2 (.own 1) tb), ?_,
    os.fs.ttyTermios, rfl, by rw [htb]⟩
  intro frame hfr
  have h1 := frag_pull3_in (LinuxMemFrag.fragFdOwn fd dq desc)
    (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (LinuxMemFrag.fragPtsToUninit args.a2 36) frame ▸ hfr
  have h1' : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a2 tb.length •
        (LinuxMemFrag.fragFdOwn fd dq desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes • frame))) := by
    rw [hlenT]; exact h1
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := tb) h1'
  exact frag_pull3_out (LinuxMemFrag.fragFdOwn fd dq desc)
    (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (LinuxMemFrag.fragPtsTo args.a2 (.own 1) tb) frame ▸ h2

/-! ## 2. `fstat` on `.stdio` (`AsmCore.execFstat`) -/

/-- `fstat` on open `stdin` (`fd = 0`) into uninitialized `fragPtsToUninit args.a1 128`:
    writes `encodeGenericStdioStat kIn` for `.pipe`/`.tty` or `env.abi.encodeStat (.file ...)` of
    length `pos + avail.length + queue.flatten.length` for `.regFile`, returning `0#64`. -/
theorem linuxStep_fstat_stdio_0_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hstatLen : env.statLen = 128)
    (henc : ∀ bs1 bs2 : List (BitVec 8), bs1.length = bs2.length →
      env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file bs1)) 1 =
      env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file bs2)) 1)
    (hpipe : env.abi.encodeDevStat 0o010600#32 0#64 = encodeGenericStdioStat .pipe := by rfl)
    (htty : env.abi.encodeDevStat 0o020620#32 0#64 = encodeGenericStdioStat .tty := by rfl) :
    let statBytes := match kIn with
      | .regFile => env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))) 1
      | k => encodeGenericStdioStat k
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
        LinuxMemFrag.fragPtsToUninit args.a1 128)
      onExit onOom
      (fun ret f => ret = 0#64 ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes) := by
  intro statBytes
  have hsbLen : statBytes.length = 128 := by
    dsimp only [statBytes]
    cases kIn with
    | pipe => exact length_encodeGenericStdioStat .pipe
    | tty => exact length_encodeGenericStdioStat .tty
    | regFile => rw [env.length_encodeStat, hstatLen]
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, _, _, hcl, hfd0_imp, _, _, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left hrel)
  have hcw := (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_right hrel)).2
  have hva128 : args.a1.toNat + 128 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (by omega) (by omega) hcw
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = kIn :=
    stdioKindOf_read_eq rfl hkIn
  have hsbEq : (match os.fs.stdioKindOf 0#64 (stdioStdinFd off0) with
      | .regFile => env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file os.fs.allStdin)) 1
      | k => encodeGenericStdioStat k) = statBytes := by
    rw [hsk]; dsimp only [statBytes]
    cases kIn with
    | pipe => rfl
    | tty => rfl
    | regFile =>
      exact henc os.fs.allStdin _ (by
        rw [List.length_replicate]
        exact allStdin_length_of_stdinInteractive hplen hdrop hq)
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have heq : execFstat env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 statBytes) os 0#64 := by
    unfold execFstat
    simp only [hfd, hlu, hkind0, hst, ↓reduceIte, hsk]
    cases kIn with
    | pipe =>
      dsimp only [statBytes] at hsbLen ⊢
      rw [hpipe, hsbLen, decide_eq_true hva128, hcw]; rfl
    | tty =>
      dsimp only [statBytes] at hsbLen ⊢
      rw [htty, hsbLen, decide_eq_true hva128, hcw]; rfl
    | regFile =>
      rw [hsk] at hsbEq
      dsimp only [] at hsbEq ⊢
      rw [hsbEq, hsbLen, decide_eq_true hva128, hcw]; rfl
  rw [heq]
  have hcwSb : m.canWrite args.a1 statBytes.length = true := by rw [hsbLen]; exact hcw
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcwSb, rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a1 statBytes, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a1 statBytes.length •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes • frame)) := by
    rw [hsbLen]
    rw [Iris.ORA.comm (x := LinuxMemFrag.fragStdinInteractive _ _ _ _ _ _ _ _),
      ← Iris.ORA.assoc] at hfr
    exact hfr
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := statBytes) h1
  rw [Iris.ORA.assoc, Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo _ _ _)] at h2
  exact h2

/-- `fstat` on an open `.stdio` descriptor `fd ≥ 1` (`fd = 1`, `fd = 2`, or dup'd `fd ≥ 3`) into
    uninitialized `fragPtsToUninit args.a1 128`. -/
theorem linuxStep_fstat_stdio_fd_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hstatLen : env.statLen = 128)
    (henc : ∀ bs1 bs2 : List (BitVec 8), bs1.length = bs2.length →
      env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file bs1)) 1 =
      env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file bs2)) 1)
    (hpipe : env.abi.encodeDevStat 0o010600#32 0#64 = encodeGenericStdioStat .pipe := by rfl)
    (htty : env.abi.encodeDevStat 0o020620#32 0#64 = encodeGenericStdioStat .tty := by rfl) :
    let k := if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut
    let statBytes := match k with
      | .regFile => env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))) 1
      | k' => encodeGenericStdioStat k'
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFstat) args
      (LinuxMemFrag.fragFdOwn fd dq desc •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragPtsToUninit args.a1 128))
      onExit onOom
      (fun ret f => ret = 0#64 ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes)) := by
  intro k statBytes
  have hsbLen : statBytes.length = 128 := by
    dsimp only [statBytes]
    cases k with
    | pipe => exact length_encodeGenericStdioStat .pipe
    | tty => exact length_encodeGenericStdioStat .tty
    | regFile => rw [env.length_encodeStat, hstatLen]
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, _, _, _, _, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have hcw := (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))).2
  have hva128 : args.a1.toNat + 128 ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (by omega) (by omega) hcw
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } = k :=
    stdioKindOf_eq hkIn hkOut hkErr
  have hsbEq : (match os.fs.stdioKindOf fd { desc with offset := off' } with
      | .regFile => env.abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file os.fs.allStdin)) 1
      | k' => encodeGenericStdioStat k') = statBytes := by
    rw [hsk]; dsimp only [statBytes]
    cases k with
    | pipe => rfl
    | tty => rfl
    | regFile =>
      exact henc os.fs.allStdin _ (by
        rw [List.length_replicate]
        exact allStdin_length_of_stdinInteractive hplen hdrop hq)
  have hst : (({ desc with offset := off' } : FdEntry).kind == FdKind.stdio) = true := by
    change (desc.kind == FdKind.stdio) = true; rw [hkind]; rfl
  have heq : execFstat env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 statBytes) os 0#64 := by
    unfold execFstat
    simp only [hlu, hst, ↓reduceIte, hsk]
    cases hk : k with
    | pipe =>
      simp only [statBytes, hk] at hsbLen ⊢
      rw [hpipe, hsbLen, decide_eq_true hva128, hcw]; rfl
    | tty =>
      simp only [statBytes, hk] at hsbLen ⊢
      rw [htty, hsbLen, decide_eq_true hva128, hcw]; rfl
    | regFile =>
      rw [hsk, hk] at hsbEq
      dsimp only [] at hsbEq ⊢
      rw [hsbEq, hsbLen, decide_eq_true hva128, hcw]; rfl
  rw [heq]
  have hcwSb : m.canWrite args.a1 statBytes.length = true := by rw [hsbLen]; exact hcw
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcwSb, rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva args.a1 statBytes, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  have h1 := frag_pull3_in (LinuxMemFrag.fragFdOwn fd dq desc)
    (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (LinuxMemFrag.fragPtsToUninit args.a1 128) frame ▸ hfr
  have h1' : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsToUninit args.a1 statBytes.length •
        (LinuxMemFrag.fragFdOwn fd dq desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes • frame))) := by
    rw [hsbLen]; exact h1
  have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := statBytes) h1'
  exact frag_pull3_out (LinuxMemFrag.fragFdOwn fd dq desc)
    (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (LinuxMemFrag.fragPtsTo args.a1 (.own 1) statBytes) frame ▸ h2

/-! ## 3. `lseek` on `.stdio` (`AsmCore.execLseek`) -/

/-- `lseek` on open non-seekable `stdin` (`fd = 0`, `kIn ∈ {.pipe, .tty}`) returns `-ESPIPE`. -/
theorem linuxStep_lseek_stdio_espipe_0 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hnonseek : kIn = .pipe ∨ kIn = .tty) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = -ESPIPE ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = kIn :=
    stdioKindOf_read_eq rfl hkIn
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have heq : execLseek env.abi args m os = SyscallResult.retVal m os (-ESPIPE) := by
    unfold execLseek
    simp only [hfd, hlu, hkind0, hst, ↓reduceIte, hsk]
    rcases hnonseek with rfl | rfl <;> rfl
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, rfl, rfl⟩

/-- `lseek` on open non-seekable `.stdio` `fd ≥ 1` (`k ∈ {.pipe, .tty}`) returns `-ESPIPE`. -/
theorem linuxStep_lseek_stdio_espipe_fd {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hnonseek : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd dq desc •
        LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = -ESPIPE ∧
        f = LinuxMemFrag.fragFdOwn fd dq desc •
          LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, _, _, _, _, _, _, _⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_right hrel)
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } =
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) :=
    stdioKindOf_eq hkIn hkOut hkErr
  have hst : (({ desc with offset := off' } : FdEntry).kind == FdKind.stdio) = true := by
    change (desc.kind == FdKind.stdio) = true; rw [hkind]; rfl
  have heq : execLseek env.abi args m os = SyscallResult.retVal m os (-ESPIPE) := by
    unfold execLseek
    simp only [hlu, hst, ↓reduceIte, hsk]
    rcases hnonseek with h | h <;> rw [h]
  rw [heq]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, rfl, rfl⟩

private theorem stdoutViewRel_setFs_of_some {os : LinuxOsState} {fs' : FsState}
    {se : Option (Iris.Excl (DiscreteVal StderrView))}
    {so : Option (Iris.Excl (DiscreteVal StdoutView))}
    (hcl : fs'.isStdioClosed 1#64 = os.fs.isStdioClosed 1#64)
    (hfd1 : ∀ d, os.fs.fds 1#64 = some d → ∃ d', fs'.fds 1#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (hso : ExclOptRel (StdoutViewRel os se) so) :
    ExclOptRel (StdoutViewRel (os.setFs fs') se) so := by
  cases so with
  | none => trivial
  | some e =>
    cases e with
    | invalid => exact False.elim hso
    | excl v =>
      rcases v with ⟨v⟩
      cases v with
      | channel evs => exact hso
      | batch bs =>
        obtain ⟨d, hd, hk, hw⟩ := hso.2.1
        obtain ⟨d', hd', hk', hw'⟩ := hfd1 d hd
        exact ⟨hcl.symm ▸ hso.1, ⟨d', hd', hk'.trans hk, hw' ▸ hw⟩, hso.2.2⟩

private theorem stderrViewRel_setFs_of_some {os : LinuxOsState} {fs' : FsState}
    {se : Option (Iris.Excl (DiscreteVal StderrView))}
    (hcl : fs'.isStdioClosed 2#64 = os.fs.isStdioClosed 2#64)
    (hfd2 : ∀ d, os.fs.fds 2#64 = some d → ∃ d', fs'.fds 2#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (hse : ExclOptRel (StderrViewRel os) se) :
    ExclOptRel (StderrViewRel (os.setFs fs')) se := by
  cases se with
  | none => trivial
  | some e =>
    cases e with
    | invalid => exact False.elim hse
    | excl v =>
      rcases v with ⟨v⟩
      cases v with
      | inChannel => trivial
      | batch bs =>
        obtain ⟨d, hd, hk, hw⟩ := hse.2.1
        obtain ⟨d', hd', hk', hw'⟩ := hfd2 d hd
        exact ⟨hcl.symm ▸ hse.1, ⟨d', hd', hk'.trans hk, hw' ▸ hw⟩, hse.2.2⟩

/-- Forward in-bounds `lseek(0, off, SEEK_CUR)` on open `.regFile` `stdin` (`fd = 0`):
    advances `pos' = pos + off`, collapses `queue` into `avail' = (avail ++ queue.flatten).drop off`,
    and returns `BitVec.ofNat 64 (pos + off)`. -/
theorem linuxStep_lseek_stdio_regfile_cur_0 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos off : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hoff : args.a1.toInt = (off : Int))
    (hin_bounds : off ≤ avail.length + queue.flatten.length)
    (hsafe : pos + off < FS_SAFE_MAX_FILESIZE) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (pos + off) ∧
        f = LinuxMemFrag.fragStdinInteractive (pos + off)
          ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, hkOut, hkErr, hcl, hfd0_imp, _, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full hrel
  have hall := linuxMemRel_stdinInteractive_allBytes hrel
  obtain ⟨hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl⟩ := linuxMemRel_stdinInteractive_stdio12 hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = .regFile :=
    stdioKindOf_read_eq rfl hkIn
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hnew_int : Int.ofNat pos + (off : Int) = ((pos + off : Nat) : Int) := by
    rw [Int.ofNat_eq_natCast]; omega
  have hbad : (decide (((pos + off : Nat) : Int) < 0) || decide (((pos + off : Nat) : Int) ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hnsafe : decide (((pos + off : Nat) : Int) ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by rw [Int.ofNat_eq_natCast]; omega)
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have htoNat : (((pos + off : Nat) : Int)).toNat = pos + off := Int.toNat_natCast (pos + off)
  let fs1 := os.fs.setStdinState os.fs.allStdin [] (pos + off)
  let fs' := fs1.setFd 0#64 (some (stdioStdinFd (pos + off)))
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m (os.setFs fs') (BitVec.ofNat 64 (pos + off)) := by
    unfold execLseek
    simp only [hfd, hwhence, hoff, hlu, hkind0, hst, hsk, SEEK_CUR_W32, SEEK_SET, SEEK_CUR,
      show ((1#32 : BitVec 32) == 3#32 || (1#32 : BitVec 32) == 4#32) = false from rfl,
      show ((1#32 : BitVec 32) == 0#32) = false from rfl,
      show ((1#32 : BitVec 32) == 1#32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    change (let curOff := os.fs.stdinPos;
      let newOff := Int.ofNat curOff + (off : Int);
      if decide (newOff < 0) || decide (newOff ≥ 2 ^ 63) then SyscallResult.retVal m os (-EINVAL)
      else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
        SyscallResult.trap m os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
      else
        let n := newOff.toNat
        let fs1' := os.fs.setStdinState os.fs.allStdin [] n
        let fs'' := fs1'.setFd 0#64 (some { stdioStdinFd off0 with offset := n })
        SyscallResult.retVal m (os.setFs fs'') (BitVec.ofNat 64 n)) = _
    dsimp only []
    rw [hposEq, hnew_int, hbad, hnsafe, htoNat]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stdinInteractive (linuxMemRel_mono_left hfr)
  have hinv1 : FsOfdInv fs1 := fsOfdInv_setStdinState hinv os.fs.allStdin [] (pos + off)
  have hfd0_1 : fs1.fds 0#64 = some (stdioStdinFd off0) := hfd0
  have hinv' : FsOfdInv fs' := fsOfdInv_setFd_existing hinv1 hfd0_1 (stdioStdinFd (pos + off)) (fun _ => ⟨rfl, rfl⟩)
  rcases hfr with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrIn, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi
  have hfreeEq : freeDynamicFds fs' = freeDynamicFds os.fs :=
    freeDynamicFds_setFd_some_existing hinv1 hfd0_1 (stdioStdinFd (pos + off)) hinv'
  have hlenAll : pos + off ≤ os.fs.allStdin.length := by
    rw [allStdin_length_of_stdinInteractive hplen hdrop hq]; omega
  have hdropAll : os.fs.allStdin.drop (pos + off) = (avail ++ queue.flatten).drop off := by
    rw [← List.drop_drop, allStdin_drop_eq_avail_append hplen hdrop hq]
  have h1_some : ∀ d, os.fs.fds 1#64 = some d →
      ∃ d', fs'.fds 1#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd1 => fs_fds_setFd_stdio_preserve_some hinv1 hfd0_1 rfl hd1
  have h2_some : ∀ d, os.fs.fds 2#64 = some d →
      ∃ d', fs'.fds 2#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd2 => fs_fds_setFd_stdio_preserve_some hinv1 hfd0_1 rfl hd2
  refine ⟨hd, hc, ha, hbrk, hphys,
    ⟨fun _ => hinv', fun fd' x hx => let ⟨hne0, hdq, e, hag, hget⟩ := hfds.2 fd' x hx;
      ⟨hne0, hdq, e, hag, fs_fds_setFd_stdio_read_entryRel hinv1 hne0.1 hfd0_1 rfl hget⟩⟩,
    hfreeEq.symm ▸ hfdc, ?_,
    stdoutViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h1_some hso,
    stderrViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h2_some hse,
    fsViewRel_setFs_congr (fs_setFd_tree fs1 ..) (fs_setFd_cwd fs1 ..) (fs_setFd_umask fs1 ..) hfs,
    hvaS, hsa, hsas, hsm, hsp⟩
  show ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive (pos + off) ((avail ++ queue.flatten).drop off)
      [] .regFile kOut kErr closed allBytes).os.stdin • frame.os.stdin)
  rw [hfrIn]
  exact ⟨(fs_setFd_stdinKind fs1 ..).trans hkIn, (fs_setFd_stdoutKind fs1 ..).trans hkOut,
    (fs_setFd_stderrKind fs1 ..).trans hkErr, (fs_setFd_stdioClosed fs1 ..).trans hcl,
    (fun _ => ⟨pos + off, by
      cases allBytes with
      | none => exact Nat.le_refl _
      | some bs =>
        have hbs := hall bs rfl
        change pos + off ≤ bs.length; rwa [← hbs],
      fs_fds_setFd_self fs1 ..⟩),
    (fun hcl0 => by
      dsimp only [LinuxOsState.setFs] at hcl0
      rw [fs_setFd_isStdioClosed fs1] at hcl0
      change os.fs.isStdioClosed 0#64 = true at hcl0
      rw [hopen0] at hcl0; cases hcl0),
    (fun ho1 => by
      dsimp only [LinuxOsState.setFs] at ho1
      rw [fs_setFd_isStdioClosed fs1] at ho1
      obtain ⟨d, hd1, hk, hw⟩ := hfd1_imp ho1
      obtain ⟨d', hd1', hk', hw'⟩ := h1_some d hd1
      exact ⟨d', hd1', hk'.trans hk, hw' ▸ hw⟩),
    (fun hc1 => by
      dsimp only [LinuxOsState.setFs] at hc1
      rw [fs_setFd_isStdioClosed fs1] at hc1
      exact fs_fds_setFd_stdio_preserve_none hinv1 hfd0_1 _ (hfd1_cl hc1)),
    (fun ho2 => by
      dsimp only [LinuxOsState.setFs] at ho2
      rw [fs_setFd_isStdioClosed fs1] at ho2
      obtain ⟨d, hd2, hk, hw⟩ := hfd2_imp ho2
      obtain ⟨d', hd2', hk', hw'⟩ := h2_some d hd2
      exact ⟨d', hd2', hk'.trans hk, hw' ▸ hw⟩),
    (fun hc2 => by
      dsimp only [LinuxOsState.setFs] at hc2
      rw [fs_setFd_isStdioClosed fs1] at hc2
      exact fs_fds_setFd_stdio_preserve_none hinv1 hfd0_1 _ (hfd2_cl hc2)),
    fs_setFd_stdinPos fs1 ..,
    by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hlenAll,
    by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hdropAll,
    fs_setFd_stdinQueue fs1 ..,
    (fun bs hbs => by
      dsimp only [LinuxOsState.setFs]
      rw [fs_setFd_allStdin fs1]
      change os.fs.allStdin ++ [].flatten = bs
      rw [List.flatten_nil, List.append_nil]
      exact hall bs hbs)⟩

/-- Forward in-bounds `lseek(fd, off, SEEK_CUR)` on a dup'd `.regFile` `.stdio` descriptor
    `fd ≥ 3` (`desc.accMode.canRead = true`, `desc.offset ≤ pos`). -/
theorem linuxStep_lseek_stdio_regfile_cur_dup {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {desc : FdEntry}
    {pos off : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio)
    (hread : desc.accMode.canRead = true)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hoff : args.a1.toInt = (off : Int))
    (hin_bounds : off ≤ avail.length + queue.flatten.length)
    (hsafe : pos + off < FS_SAFE_MAX_FILESIZE) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
        LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (pos + off) ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := pos + off } •
          LinuxMemFrag.fragStdinInteractive (pos + off)
            ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hne0, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  have hfd_lt_max := linuxMemRel_fd_lt_maxOpenFds (linuxMemRel_mono_left hrel)
  obtain ⟨hkIn, hkOut, hkErr, hcl, hfd0_imp, hfd0_cl, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_right hrel)
  have hall := linuxMemRel_stdinInteractive_allBytes (linuxMemRel_mono_right hrel)
  obtain ⟨hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl⟩ :=
    linuxMemRel_stdinInteractive_stdio12 (linuxMemRel_mono_right hrel)
  have hmaxF : FsState.maxOpenFds = 1024 := rfl
  have hslt := slt_zero32_false_of_ze64 hfd (by omega)
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } = .regFile :=
    stdioKindOf_read_eq hread hkIn
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hnew_int : Int.ofNat pos + (off : Int) = ((pos + off : Nat) : Int) := by
    rw [Int.ofNat_eq_natCast]; omega
  have hbad : (decide (((pos + off : Nat) : Int) < 0) || decide (((pos + off : Nat) : Int) ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hnsafe : decide (((pos + off : Nat) : Int) ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by rw [Int.ofNat_eq_natCast]; omega)
  have hst : (({ desc with offset := off' } : FdEntry).kind == FdKind.stdio) = true := by
    change (desc.kind == FdKind.stdio) = true; rw [hkind]; rfl
  have htoNat : (((pos + off : Nat) : Int)).toNat = pos + off := Int.toNat_natCast (pos + off)
  let fs1 := os.fs.setStdinState os.fs.allStdin [] (pos + off)
  let fs' := fs1.setFd fd (some { desc with offset := pos + off })
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m (os.setFs fs') (BitVec.ofNat 64 (pos + off)) := by
    unfold execLseek
    simp only [hwhence, hoff, hlu, hst, hsk, SEEK_CUR_W32, SEEK_SET, SEEK_CUR,
      show ((1#32 : BitVec 32) == 3#32 || (1#32 : BitVec 32) == 4#32) = false from rfl,
      show ((1#32 : BitVec 32) == 0#32) = false from rfl,
      show ((1#32 : BitVec 32) == 1#32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    change (let curOff := os.fs.stdinPos;
      let newOff := Int.ofNat curOff + (off : Int);
      if decide (newOff < 0) || decide (newOff ≥ 2 ^ 63) then SyscallResult.retVal m os (-EINVAL)
      else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
        SyscallResult.trap m os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
      else
        let n := newOff.toNat
        let fs1' := os.fs.setStdinState os.fs.allStdin [] n
        let fs'' := fs1'.setFd fd (some { desc with offset := n })
        SyscallResult.retVal m (os.setFs fs'') (BitVec.ofNat 64 n)) = _
    dsimp only []
    rw [hposEq, hnew_int, hbad, hnsafe, htoNat]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_fdOwn (linuxMemRel_mono_left (linuxMemRel_mono_left hfr))
  have hinv1 : FsOfdInv fs1 := fsOfdInv_setStdinState hinv os.fs.allStdin [] (pos + off)
  have hfd_1 : fs1.fds fd = some { desc with offset := off' } := hsfd
  have hinv' : FsOfdInv fs' := fsOfdInv_setFd_existing hinv1 hfd_1 _ (fun h => h)
  have hfrFd : frame.os.fds fd = none := by
    have hfr' := (Iris.ORA.assoc (x := LinuxMemFrag.fragFdOwn fd (.own 1) desc)).symm ▸ hfr
    have h := frame_fds_none_of_own_left hne0 hfr'
    exact h
  rcases hfr with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp⟩
  have hsi' : ExclOptRel (StdinViewRel os _)
      ((LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed allBytes).os.stdin • frame.os.stdin) := hsi
  obtain ⟨hfrIn, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi'
  have hfreeEq : freeDynamicFds fs' = freeDynamicFds os.fs :=
    freeDynamicFds_setFd_some_existing hinv1 hfd_1 _ hinv'
  have hlenAll : pos + off ≤ os.fs.allStdin.length := by
    rw [allStdin_length_of_stdinInteractive hplen hdrop hq]; omega
  have hdropAll : os.fs.allStdin.drop (pos + off) = (avail ++ queue.flatten).drop off := by
    rw [← List.drop_drop, allStdin_drop_eq_avail_append hplen hdrop hq]
  have h1_some : ∀ d, os.fs.fds 1#64 = some d →
      ∃ d', fs'.fds 1#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd1 => fs_fds_setFd_stdio_preserve_some hinv1 hfd_1 rfl hd1
  have h2_some : ∀ d, os.fs.fds 2#64 = some d →
      ∃ d', fs'.fds 2#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd2 => fs_fds_setFd_stdio_preserve_some hinv1 hfd_1 rfl hd2
  refine ⟨hd, hc, ha, hbrk, hphys, ⟨fun _ => hinv', ?_⟩, hfreeEq.symm ▸ hfdc, ?_,
    stdoutViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h1_some hso,
    stderrViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h2_some hse,
    fsViewRel_setFs_congr (fs_setFd_tree fs1 ..) (fs_setFd_cwd fs1 ..) (fs_setFd_umask fs1 ..) hfs,
    hvaS, hsa, hsas, hsm, hsp⟩
  · intro k x hkx
    by_cases hk : k = fd
    · subst hk
      change ((LinuxMemFrag.fragFdOwn k (.own 1) { desc with offset := pos + off }).os.fds k •
        (LinuxMemFrag.fragStdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes).os.fds k) •
        frame.os.fds k = some x at hkx
      rw [show (LinuxMemFrag.fragFdOwn k (.own 1) { desc with offset := pos + off }).os.fds k =
            some (.own 1, Iris.toAgree ⟨{ desc with offset := pos + off }⟩) by
          simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0], hfrFd] at hkx
      injection hkx with hx; subst hx
      exact ⟨⟨hne0, hfd_lt_max⟩, Iris.DFrac.valid_own_one, { desc with offset := pos + off }, rfl,
        fdsEntryRel_of_eq (fs_fds_setFd_self fs1 ..)⟩
    · obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds.2 k x (by
        change ((LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k •
          (LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed allBytes).os.fds k) •
          frame.os.fds k = some x
        change ((LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := pos + off }).os.fds k •
          (LinuxMemFrag.fragStdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes).os.fds k) •
          frame.os.fds k = some x at hkx
        simp [LinuxMemFrag.fragFdOwn, LinuxMemFrag.fragStdinInteractive, hne0, hk] at hkx ⊢; exact hkx)
      exact ⟨hne0_k, hdq_x, e0, hag_x, fs_fds_setFd_stdio_read_entryRel hinv1 hk hfd_1 rfl hs0⟩
  · change ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive (pos + off) ((avail ++ queue.flatten).drop off)
      [] .regFile kOut kErr closed allBytes).os.stdin • frame.os.stdin)
    rw [hfrIn]
    exact ⟨(fs_setFd_stdinKind fs1 ..).trans hkIn, (fs_setFd_stdoutKind fs1 ..).trans hkOut,
      (fs_setFd_stderrKind fs1 ..).trans hkErr, (fs_setFd_stdioClosed fs1 ..).trans hcl,
      (fun ho => by
        dsimp only [LinuxOsState.setFs] at ho
        rw [fs_setFd_isStdioClosed fs1] at ho
        obtain ⟨off0, hoff0, hget0⟩ := hfd0_imp ho
        obtain ⟨off0', hoff0_eq, hget0'⟩ :=
          fs_fds_setFd_stdio_zero_of_ne (d := { desc with offset := pos + off }) hne0.symm hfd_1 rfl hget0
        refine ⟨off0', ?_, hget0'⟩
        rcases hoff0_eq with h0 | h0
        · rw [h0]
          cases allBytes with
          | none => change off0 ≤ pos at hoff0; change off0 ≤ pos + off; omega
          | some bs => exact hoff0
        · rw [h0]
          cases allBytes with
          | none => exact Nat.le_refl _
          | some bs => have hbs := hall bs rfl; change pos + off ≤ bs.length; rwa [← hbs]),
      (fun hcl0 => by
        dsimp only [LinuxOsState.setFs] at hcl0
        rw [fs_setFd_isStdioClosed fs1] at hcl0
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd0_cl hcl0)),
      (fun ho1 => by
        dsimp only [LinuxOsState.setFs] at ho1
        rw [fs_setFd_isStdioClosed fs1] at ho1
        obtain ⟨d, hd1, hk, hw⟩ := hfd1_imp ho1
        obtain ⟨d', hd1', hk', hw'⟩ := h1_some d hd1
        exact ⟨d', hd1', hk'.trans hk, hw' ▸ hw⟩),
      (fun hc1 => by
        dsimp only [LinuxOsState.setFs] at hc1
        rw [fs_setFd_isStdioClosed fs1] at hc1
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd1_cl hc1)),
      (fun ho2 => by
        dsimp only [LinuxOsState.setFs] at ho2
        rw [fs_setFd_isStdioClosed fs1] at ho2
        obtain ⟨d, hd2, hk, hw⟩ := hfd2_imp ho2
        obtain ⟨d', hd2', hk', hw'⟩ := h2_some d hd2
        exact ⟨d', hd2', hk'.trans hk, hw' ▸ hw⟩),
      (fun hc2 => by
        dsimp only [LinuxOsState.setFs] at hc2
        rw [fs_setFd_isStdioClosed fs1] at hc2
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd2_cl hc2)),
      fs_setFd_stdinPos fs1 ..,
      by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hlenAll,
      by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hdropAll,
      fs_setFd_stdinQueue fs1 ..,
      (fun bs hbs => by
        dsimp only [LinuxOsState.setFs]
        rw [fs_setFd_allStdin fs1]
        change os.fs.allStdin ++ [].flatten = bs
        rw [List.flatten_nil, List.append_nil]
        exact hall bs hbs)⟩

/-- Backward in-bounds `lseek(0, -off, SEEK_CUR)` on open `.regFile` `stdin` (`fd = 0`) with
    tracked full stream `some allBytes`: rewinds `pos' = pos - off`, sets
    `avail' = allBytes.drop (pos - off)` and `queue' = []`, and returns `BitVec.ofNat 64 (pos - off)`. -/
theorem linuxStep_lseek_stdio_regfile_cur_0_back {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos off : Nat} {avail allBytes : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hoff : args.a1.toInt = -(off : Int))
    (hin_bounds : off ≤ pos)
    (hsafe : pos < FS_SAFE_MAX_FILESIZE) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (pos - off) ∧
        f = LinuxMemFrag.fragStdinInteractive (pos - off)
          (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, hkOut, hkErr, hcl, hfd0_imp, _, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full hrel
  have hall : os.fs.allStdin = allBytes := linuxMemRel_stdinInteractive_allBytes hrel allBytes rfl
  obtain ⟨hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl⟩ := linuxMemRel_stdinInteractive_stdio12 hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = .regFile :=
    stdioKindOf_read_eq rfl hkIn
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hnew_int : Int.ofNat pos + (-(off : Int)) = ((pos - off : Nat) : Int) := by
    rw [Int.ofNat_eq_natCast]; omega
  have hbad : (decide (((pos - off : Nat) : Int) < 0) || decide (((pos - off : Nat) : Int) ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hnsafe : decide (((pos - off : Nat) : Int) ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by rw [Int.ofNat_eq_natCast]; omega)
  have hkind0 : (stdioStdinFd off0).kind = .stdio := rfl
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  have htoNat : (((pos - off : Nat) : Int)).toNat = pos - off := Int.toNat_natCast (pos - off)
  let fs1 := os.fs.setStdinState os.fs.allStdin [] (pos - off)
  let fs' := fs1.setFd 0#64 (some (stdioStdinFd (pos - off)))
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m (os.setFs fs') (BitVec.ofNat 64 (pos - off)) := by
    unfold execLseek
    simp only [hfd, hwhence, hoff, hlu, hkind0, hst, hsk, SEEK_CUR_W32, SEEK_SET, SEEK_CUR,
      show ((1#32 : BitVec 32) == 3#32 || (1#32 : BitVec 32) == 4#32) = false from rfl,
      show ((1#32 : BitVec 32) == 0#32) = false from rfl,
      show ((1#32 : BitVec 32) == 1#32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    change (let curOff := os.fs.stdinPos;
      let newOff := Int.ofNat curOff + (-(off : Int));
      if decide (newOff < 0) || decide (newOff ≥ 2 ^ 63) then SyscallResult.retVal m os (-EINVAL)
      else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
        SyscallResult.trap m os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
      else
        let n := newOff.toNat
        let fs1' := os.fs.setStdinState os.fs.allStdin [] n
        let fs'' := fs1'.setFd 0#64 (some { stdioStdinFd off0 with offset := n })
        SyscallResult.retVal m (os.setFs fs'') (BitVec.ofNat 64 n)) = _
    dsimp only []
    rw [hposEq, hnew_int, hbad, hnsafe, htoNat]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stdinInteractive (linuxMemRel_mono_left hfr)
  have hinv1 : FsOfdInv fs1 := fsOfdInv_setStdinState hinv os.fs.allStdin [] (pos - off)
  have hfd0_1 : fs1.fds 0#64 = some (stdioStdinFd off0) := hfd0
  have hinv' : FsOfdInv fs' := fsOfdInv_setFd_existing hinv1 hfd0_1 (stdioStdinFd (pos - off)) (fun _ => ⟨rfl, rfl⟩)
  rcases hfr with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrIn, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi
  have hfreeEq : freeDynamicFds fs' = freeDynamicFds os.fs :=
    freeDynamicFds_setFd_some_existing hinv1 hfd0_1 (stdioStdinFd (pos - off)) hinv'
  have hlenAll : pos - off ≤ os.fs.allStdin.length := by
    have hlen1 := allStdin_length_of_stdinInteractive hplen hdrop hq; omega
  have hdropAll : os.fs.allStdin.drop (pos - off) = allBytes.drop (pos - off) := by rw [hall]
  have h1_some : ∀ d, os.fs.fds 1#64 = some d →
      ∃ d', fs'.fds 1#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd1 => fs_fds_setFd_stdio_preserve_some hinv1 hfd0_1 rfl hd1
  have h2_some : ∀ d, os.fs.fds 2#64 = some d →
      ∃ d', fs'.fds 2#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd2 => fs_fds_setFd_stdio_preserve_some hinv1 hfd0_1 rfl hd2
  refine ⟨hd, hc, ha, hbrk, hphys,
    ⟨fun _ => hinv', fun fd' x hx => let ⟨hne0, hdq, e, hag, hget⟩ := hfds.2 fd' x hx;
      ⟨hne0, hdq, e, hag, fs_fds_setFd_stdio_read_entryRel hinv1 hne0.1 hfd0_1 rfl hget⟩⟩,
    hfreeEq.symm ▸ hfdc, ?_,
    stdoutViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h1_some hso,
    stderrViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h2_some hse,
    fsViewRel_setFs_congr (fs_setFd_tree fs1 ..) (fs_setFd_cwd fs1 ..) (fs_setFd_umask fs1 ..) hfs,
    hvaS, hsa, hsas, hsm, hsp⟩
  show ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive (pos - off) (allBytes.drop (pos - off))
      [] .regFile kOut kErr closed (some allBytes)).os.stdin • frame.os.stdin)
  rw [hfrIn]
  exact ⟨(fs_setFd_stdinKind fs1 ..).trans hkIn, (fs_setFd_stdoutKind fs1 ..).trans hkOut,
    (fs_setFd_stderrKind fs1 ..).trans hkErr, (fs_setFd_stdioClosed fs1 ..).trans hcl,
    (fun _ => ⟨pos - off, by change pos - off ≤ allBytes.length; rwa [← hall],
      fs_fds_setFd_self fs1 ..⟩),
    (fun hcl0 => by
      dsimp only [LinuxOsState.setFs] at hcl0
      rw [fs_setFd_isStdioClosed fs1] at hcl0
      change os.fs.isStdioClosed 0#64 = true at hcl0
      rw [hopen0] at hcl0; cases hcl0),
    (fun ho1 => by
      dsimp only [LinuxOsState.setFs] at ho1
      rw [fs_setFd_isStdioClosed fs1] at ho1
      obtain ⟨d, hd1, hk, hw⟩ := hfd1_imp ho1
      obtain ⟨d', hd1', hk', hw'⟩ := h1_some d hd1
      exact ⟨d', hd1', hk'.trans hk, hw' ▸ hw⟩),
    (fun hc1 => by
      dsimp only [LinuxOsState.setFs] at hc1
      rw [fs_setFd_isStdioClosed fs1] at hc1
      exact fs_fds_setFd_stdio_preserve_none hinv1 hfd0_1 _ (hfd1_cl hc1)),
    (fun ho2 => by
      dsimp only [LinuxOsState.setFs] at ho2
      rw [fs_setFd_isStdioClosed fs1] at ho2
      obtain ⟨d, hd2, hk, hw⟩ := hfd2_imp ho2
      obtain ⟨d', hd2', hk', hw'⟩ := h2_some d hd2
      exact ⟨d', hd2', hk'.trans hk, hw' ▸ hw⟩),
    (fun hc2 => by
      dsimp only [LinuxOsState.setFs] at hc2
      rw [fs_setFd_isStdioClosed fs1] at hc2
      exact fs_fds_setFd_stdio_preserve_none hinv1 hfd0_1 _ (hfd2_cl hc2)),
    fs_setFd_stdinPos fs1 ..,
    by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hlenAll,
    by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hdropAll,
    fs_setFd_stdinQueue fs1 ..,
    (fun bs hbs => by
      have hbs' : allBytes = bs := Option.some.inj hbs
      rw [← hbs']
      dsimp only [LinuxOsState.setFs]
      rw [fs_setFd_allStdin fs1]
      change os.fs.allStdin ++ [].flatten = allBytes
      rw [List.flatten_nil, List.append_nil]
      exact hall)⟩

/-- Backward in-bounds `lseek(fd, -off, SEEK_CUR)` on a dup'd `.regFile` `.stdio` descriptor
    `fd ≥ 3` (`desc.accMode.canRead = true`, `desc.offset ≤ pos`) with tracked full stream
    `some allBytes`. -/
theorem linuxStep_lseek_stdio_regfile_cur_dup_back {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {desc : FdEntry}
    {pos off : Nat} {avail allBytes : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio)
    (hread : desc.accMode.canRead = true)
    (hwhence : args.a2.truncate 32 = SEEK_CUR_W32)
    (hoff : args.a1.toInt = -(off : Int))
    (hin_bounds : off ≤ pos)
    (hsafe : pos < FS_SAFE_MAX_FILESIZE) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execLseek) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
        LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 (pos - off) ∧
        f = LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := pos - off } •
          LinuxMemFrag.fragStdinInteractive (pos - off)
            (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes)) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hne0, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, hcl, hfd0_imp, hfd0_cl, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_right hrel)
  have hall : os.fs.allStdin = allBytes :=
    linuxMemRel_stdinInteractive_allBytes (linuxMemRel_mono_right hrel) allBytes rfl
  obtain ⟨hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl⟩ :=
    linuxMemRel_stdinInteractive_stdio12 (linuxMemRel_mono_right hrel)
  have hmaxF : FsState.maxOpenFds = 1024 := rfl
  have hslt := slt_zero32_false_of_ze64 hfd (by omega)
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hsk : os.fs.stdioKindOf fd { desc with offset := off' } = .regFile :=
    stdioKindOf_read_eq hread hkIn
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hnew_int : Int.ofNat pos + (-(off : Int)) = ((pos - off : Nat) : Int) := by
    rw [Int.ofNat_eq_natCast]; omega
  have hbad : (decide (((pos - off : Nat) : Int) < 0) || decide (((pos - off : Nat) : Int) ≥ 2 ^ 63)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hnsafe : decide (((pos - off : Nat) : Int) ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) = false :=
    decide_eq_false (by rw [Int.ofNat_eq_natCast]; omega)
  have hst : (({ desc with offset := off' } : FdEntry).kind == FdKind.stdio) = true := by
    change (desc.kind == FdKind.stdio) = true; rw [hkind]; rfl
  have htoNat : (((pos - off : Nat) : Int)).toNat = pos - off := Int.toNat_natCast (pos - off)
  let fs1 := os.fs.setStdinState os.fs.allStdin [] (pos - off)
  let fs' := fs1.setFd fd (some { desc with offset := pos - off })
  have heq : execLseek env.abi args m os =
      SyscallResult.retVal m (os.setFs fs') (BitVec.ofNat 64 (pos - off)) := by
    unfold execLseek
    simp only [hwhence, hoff, hlu, hst, hsk, SEEK_CUR_W32, SEEK_SET, SEEK_CUR,
      show ((1#32 : BitVec 32) == 3#32 || (1#32 : BitVec 32) == 4#32) = false from rfl,
      show ((1#32 : BitVec 32) == 0#32) = false from rfl,
      show ((1#32 : BitVec 32) == 1#32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    change (let curOff := os.fs.stdinPos;
      let newOff := Int.ofNat curOff + (-(off : Int));
      if decide (newOff < 0) || decide (newOff ≥ 2 ^ 63) then SyscallResult.retVal m os (-EINVAL)
      else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
        SyscallResult.trap m os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
      else
        let n := newOff.toNat
        let fs1' := os.fs.setStdinState os.fs.allStdin [] n
        let fs'' := fs1'.setFd fd (some { desc with offset := n })
        SyscallResult.retVal m (os.setFs fs'') (BitVec.ofNat 64 n)) = _
    dsimp only []
    rw [hposEq, hnew_int, hbad, hnsafe, htoNat]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_fdOwn (linuxMemRel_mono_left (linuxMemRel_mono_left hfr))
  have hinv1 : FsOfdInv fs1 := fsOfdInv_setStdinState hinv os.fs.allStdin [] (pos - off)
  have hfd_1 : fs1.fds fd = some { desc with offset := off' } := hsfd
  have hinv' : FsOfdInv fs' := fsOfdInv_setFd_existing hinv1 hfd_1 _ (fun h => h)
  have hfrFd : frame.os.fds fd = none := by
    have hfr' := (Iris.ORA.assoc (x := LinuxMemFrag.fragFdOwn fd (.own 1) desc)).symm ▸ hfr
    have h := frame_fds_none_of_own_left hne0 hfr'
    exact h
  rcases hfr with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp⟩
  have hsi' : ExclOptRel (StdinViewRel os _)
      ((LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)).os.stdin • frame.os.stdin) := hsi
  obtain ⟨hfrIn, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi'
  have hfreeEq : freeDynamicFds fs' = freeDynamicFds os.fs :=
    freeDynamicFds_setFd_some_existing hinv1 hfd_1 _ hinv'
  have hlenAll : pos - off ≤ os.fs.allStdin.length := by
    have hlen1 := allStdin_length_of_stdinInteractive hplen hdrop hq; omega
  have hdropAll : os.fs.allStdin.drop (pos - off) = allBytes.drop (pos - off) := by rw [hall]
  have h1_some : ∀ d, os.fs.fds 1#64 = some d →
      ∃ d', fs'.fds 1#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd1 => fs_fds_setFd_stdio_preserve_some hinv1 hfd_1 rfl hd1
  have h2_some : ∀ d, os.fs.fds 2#64 = some d →
      ∃ d', fs'.fds 2#64 = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode :=
    fun d hd2 => fs_fds_setFd_stdio_preserve_some hinv1 hfd_1 rfl hd2
  refine ⟨hd, hc, ha, hbrk, hphys, ⟨fun _ => hinv', ?_⟩, hfreeEq.symm ▸ hfdc, ?_,
    stdoutViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h1_some hso,
    stderrViewRel_setFs_of_some (fs_setFd_isStdioClosed fs1 ..) h2_some hse,
    fsViewRel_setFs_congr (fs_setFd_tree fs1 ..) (fs_setFd_cwd fs1 ..) (fs_setFd_umask fs1 ..) hfs,
    hvaS, hsa, hsas, hsm, hsp⟩
  · intro k x hkx
    by_cases hk : k = fd
    · subst hk
      change ((LinuxMemFrag.fragFdOwn k (.own 1) { desc with offset := pos - off }).os.fds k •
        (LinuxMemFrag.fragStdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes)).os.fds k) •
        frame.os.fds k = some x at hkx
      rw [show (LinuxMemFrag.fragFdOwn k (.own 1) { desc with offset := pos - off }).os.fds k =
            some (.own 1, Iris.toAgree ⟨{ desc with offset := pos - off }⟩) by
          simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0], hfrFd] at hkx
      injection hkx with hx; subst hx
      exact ⟨⟨hne0, hfd_lt⟩, Iris.DFrac.valid_own_one, { desc with offset := pos - off }, rfl,
        fdsEntryRel_of_eq (fs_fds_setFd_self fs1 ..)⟩
    · obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds.2 k x (by
        change ((LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k •
          (LinuxMemFrag.fragStdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)).os.fds k) •
          frame.os.fds k = some x
        change ((LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := pos - off }).os.fds k •
          (LinuxMemFrag.fragStdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes)).os.fds k) •
          frame.os.fds k = some x at hkx
        simp [LinuxMemFrag.fragFdOwn, LinuxMemFrag.fragStdinInteractive, hne0, hk] at hkx ⊢; exact hkx)
      exact ⟨hne0_k, hdq_x, e0, hag_x, fs_fds_setFd_stdio_read_entryRel hinv1 hk hfd_1 rfl hs0⟩
  · change ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive (pos - off) (allBytes.drop (pos - off))
      [] .regFile kOut kErr closed (some allBytes)).os.stdin • frame.os.stdin)
    rw [hfrIn]
    exact ⟨(fs_setFd_stdinKind fs1 ..).trans hkIn, (fs_setFd_stdoutKind fs1 ..).trans hkOut,
      (fs_setFd_stderrKind fs1 ..).trans hkErr, (fs_setFd_stdioClosed fs1 ..).trans hcl,
      (fun ho => by
        dsimp only [LinuxOsState.setFs] at ho
        rw [fs_setFd_isStdioClosed fs1] at ho
        obtain ⟨off0, hoff0, hget0⟩ := hfd0_imp ho
        obtain ⟨off0', hoff0_eq, hget0'⟩ :=
          fs_fds_setFd_stdio_zero_of_ne (d := { desc with offset := pos - off }) hne0.symm hfd_1 rfl hget0
        refine ⟨off0', ?_, hget0'⟩
        rcases hoff0_eq with rfl | rfl
        · exact hoff0
        · change pos - off ≤ allBytes.length; rwa [← hall]),
      (fun hcl0 => by
        dsimp only [LinuxOsState.setFs] at hcl0
        rw [fs_setFd_isStdioClosed fs1] at hcl0
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd0_cl hcl0)),
      (fun ho1 => by
        dsimp only [LinuxOsState.setFs] at ho1
        rw [fs_setFd_isStdioClosed fs1] at ho1
        obtain ⟨d, hd1, hk, hw⟩ := hfd1_imp ho1
        obtain ⟨d', hd1', hk', hw'⟩ := h1_some d hd1
        exact ⟨d', hd1', hk'.trans hk, hw' ▸ hw⟩),
      (fun hc1 => by
        dsimp only [LinuxOsState.setFs] at hc1
        rw [fs_setFd_isStdioClosed fs1] at hc1
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd1_cl hc1)),
      (fun ho2 => by
        dsimp only [LinuxOsState.setFs] at ho2
        rw [fs_setFd_isStdioClosed fs1] at ho2
        obtain ⟨d, hd2, hk, hw⟩ := hfd2_imp ho2
        obtain ⟨d', hd2', hk', hw'⟩ := h2_some d hd2
        exact ⟨d', hd2', hk'.trans hk, hw' ▸ hw⟩),
      (fun hc2 => by
        dsimp only [LinuxOsState.setFs] at hc2
        rw [fs_setFd_isStdioClosed fs1] at hc2
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd2_cl hc2)),
      fs_setFd_stdinPos fs1 ..,
      by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hlenAll,
      by dsimp only [LinuxOsState.setFs, fs']; rw [fs_setFd_stdin fs1]; exact hdropAll,
      fs_setFd_stdinQueue fs1 ..,
      (fun bs hbs => by
        have hbs' : allBytes = bs := Option.some.inj hbs
        rw [← hbs']
        dsimp only [LinuxOsState.setFs]
        rw [fs_setFd_allStdin fs1]
        change os.fs.allStdin ++ [].flatten = allBytes
        rw [List.flatten_nil, List.append_nil]
        exact hall)⟩

/-! ## 4. `close` on `.stdio` (`AsmCore.execClose`) -/

/-- `close(0)` on open interactive `stdin`: sets bit 0 in `closed` (`closed ||| 1#3`) and returns `0#64`. -/
theorem linuxStep_close_stdio_0 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execClose) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = 0#64 ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3) allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, hkOut, hkErr, hcl, hfd0_imp, _, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full hrel
  have hall := linuxMemRel_stdinInteractive_allBytes hrel
  obtain ⟨hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl⟩ := linuxMemRel_stdinInteractive_stdio12 hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  have hlu := fs_lookupFd_eq_ok_of_fds h0eq hslt hfd0
  let fs1 := (os.fs.setFd 0#64 none).closeStdio 0#64
  have heq : execClose env.abi args m os = SyscallResult.retVal m (os.setFs fs1) 0#64 := by
    unfold execClose
    simp only [hfd, hlu]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_stdinInteractive (linuxMemRel_mono_left hfr)
  have hinv1 : FsOfdInv fs1 := fsOfdInv_closeStdio (fsOfdInv_setFd_none hinv 0#64) 0#64
  rcases hfr with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrIn, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi
  have hfs1_fds_ne : ∀ k, k ≠ 0#64 → fs1.fds k = os.fs.fds k := fun k hne =>
    fs_fds_setFd_none_ne os.fs hne
  have hfreeEq : freeDynamicFds fs1 = freeDynamicFds os.fs := by
    unfold freeDynamicFds; refine List.countP_congr fun i hi => ?_
    have hlt := List.mem_range.mp hi; have hmaxF : FsState.maxOpenFds = 1024 := rfl
    have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
    rw [hfs1_fds_ne _ hne]
  have hcl' : fs1.stdioClosed = closed ||| 1#3 := by
    change (os.fs.stdioClosed ||| (1#3 <<< (0#64 : BitVec 64).toNat)) = closed ||| 1#3
    rw [hcl]; rfl
  have hclosed0 : fs1.isStdioClosed 0#64 = true := by
    simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
    change (decide ((0#64 : BitVec 64).toNat < 3) &&
      (((fs1.stdioClosed.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) = true
    rw [hcl']
    have hbit : ∀ c : BitVec 3, (decide ((0#64 : BitVec 64).toNat < 3) &&
        ((((c ||| 1#3).toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) = true := by decide
    exact hbit closed
  have hcl1_eq : fs1.isStdioClosed 1#64 = os.fs.isStdioClosed 1#64 := by
    simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
    change (decide ((1#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) =
      (decide ((1#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1))
    rw [hcl', hcl]
    have h : ∀ c : BitVec 3,
        (decide ((1#64 : BitVec 64).toNat < 3) && ((((c ||| 1#3).toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) =
        (decide ((1#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
    exact h closed
  have hcl2_eq : fs1.isStdioClosed 2#64 = os.fs.isStdioClosed 2#64 := by
    simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
    change (decide ((2#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) =
      (decide ((2#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1))
    rw [hcl', hcl]
    have h : ∀ c : BitVec 3,
        (decide ((2#64 : BitVec 64).toNat < 3) && ((((c ||| 1#3).toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) =
        (decide ((2#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
    exact h closed
  have hfd1_eq : fs1.fds 1#64 = os.fs.fds 1#64 := hfs1_fds_ne 1#64 (by decide)
  have hfd2_eq : fs1.fds 2#64 = os.fs.fds 2#64 := hfs1_fds_ne 2#64 (by decide)
  refine ⟨hd, hc, ha, hbrk, hphys,
    ⟨fun _ => hinv1, fun fd' x hx => let ⟨hne0, hdq, e, hag, hget⟩ := hfds.2 fd' x hx;
      ⟨hne0, hdq, e, hag, fdsEntryRel_congr (hfs1_fds_ne fd' hne0.1) hget⟩⟩,
    hfreeEq.symm ▸ hfdc, ?_,
    stdoutViewRel_setFs_of_some hcl1_eq (fun d hd1 => ⟨d, hfd1_eq.trans hd1, rfl, rfl⟩) hso,
    stderrViewRel_setFs_of_some hcl2_eq (fun d hd2 => ⟨d, hfd2_eq.trans hd2, rfl, rfl⟩) hse,
    hfs, hvaS, hsa, hsas, hsm, hsp⟩
  show ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3) allBytes).os.stdin • frame.os.stdin)
  rw [hfrIn]
  exact ⟨hkIn, hkOut, hkErr, hcl',
    (fun ho => by change fs1.isStdioClosed 0#64 = false at ho; rw [hclosed0] at ho; cases ho),
    (fun _ => fs_fds_setFd_self os.fs 0#64 none),
    (fun ho => hfd1_eq.symm ▸ hfd1_imp (hcl1_eq ▸ ho)),
    (fun hc1 => hfd1_eq.symm ▸ hfd1_cl (hcl1_eq ▸ hc1)),
    (fun ho => hfd2_eq.symm ▸ hfd2_imp (hcl2_eq ▸ ho)),
    (fun hc2 => hfd2_eq.symm ▸ hfd2_cl (hcl2_eq ▸ hc2)),
    hposEq, hplen, hdrop, hq,
    (fun bs hbs => hall bs hbs)⟩

/-- `close(fd)` on open `stdout` (`fd = 1`) or `stderr` (`fd = 2`) in interactive channel mode:
    consumes `fragFdOwn fd (.own 1) desc`, sets bit `fd` in `closed`, and returns `0#64`. -/
theorem linuxStep_close_stdio_12 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd12 : fd = 1#64 ∨ fd = 2#64)
    (hkind : desc.kind = .stdio)
    (hnot_read : desc.accMode.canRead = false) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execClose) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          LinuxMemFrag.fragChannelTrace evs))
      onExit onOom
      (fun ret f => ret = 0#64 ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| (1#3 <<< fd.toNat)) allBytes •
          LinuxMemFrag.fragChannelTrace evs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hne0, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨hkIn, hkOut, hkErr, hcl, hfd0_imp, hfd0_cl, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have hall := linuxMemRel_stdinInteractive_allBytes (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  obtain ⟨hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl⟩ :=
    linuxMemRel_stdinInteractive_stdio12 (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have hslt := slt_zero32_false_of_ze64 hfd (by rcases hfd12 with rfl | rfl <;> decide)
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have _ := hnot_read
  let fs1 := (os.fs.setFd fd none).closeStdio fd
  have heq : execClose env.abi args m os = SyscallResult.retVal m (os.setFs fs1) 0#64 := by
    unfold execClose
    simp only [hlu, hkind]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_fdOwn (linuxMemRel_mono_left (linuxMemRel_mono_left hfr))
  have hinv1 : FsOfdInv fs1 := fsOfdInv_closeStdio (fsOfdInv_setFd_none hinv fd) fd
  have hfrFd : frame.os.fds fd = none := by
    have hfr' := (Iris.ORA.assoc (x := LinuxMemFrag.fragFdOwn fd (.own 1) desc)).symm ▸ hfr
    have h := frame_fds_none_of_own_left hne0 hfr'
    exact h
  rcases hfr with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp⟩
  have hsi' : ExclOptRel (StdinViewRel os _)
      ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes).os.stdin •
        ((LinuxMemFrag.fragChannelTrace evs).os.stdin • frame.os.stdin)) := hsi
  obtain ⟨hfrIn, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi'
  have hfrIn0 : frame.os.stdin = none := hfrIn
  have hso' : ExclOptRel (StdoutViewRel os ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr))
      ((LinuxMemFrag.fragChannelTrace evs).os.stdout • frame.os.stdout) := hso
  obtain ⟨hfrOut, _, hChEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hso'
  have hse' : ExclOptRel (StderrViewRel os)
      ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr) := hse
  obtain ⟨hfrErr, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hse'
  have hlt3 : fd.toNat < 3 := by rcases hfd12 with rfl | rfl <;> decide
  have hfs1_fds_close : ∀ k, fs1.fds k = (os.fs.setFd fd none).fds k := fun k => by
    simp only [fs1, FsState.closeStdio, ProcFsState.closeStdio, hlt3, ↓reduceIte, FsState.fds]
  have hfs1_fds_ne : ∀ k, k ≠ fd → fs1.fds k = os.fs.fds k := fun k hne =>
    (hfs1_fds_close k).trans (fs_fds_setFd_none_ne os.fs hne)
  have hfs1_fds_self : fs1.fds fd = none :=
    (hfs1_fds_close fd).trans (fs_fds_setFd_self os.fs fd none)
  have hfreeEq : freeDynamicFds fs1 = freeDynamicFds os.fs := by
    unfold freeDynamicFds; refine List.countP_congr fun i hi => ?_
    have hlt := List.mem_range.mp hi; have hmaxF : FsState.maxOpenFds = 1024 := rfl
    have hne : BitVec.ofNat 64 (i + 3) ≠ fd := fun h => by
      have hv := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      rcases hfd12 with rfl | rfl <;> simp at hv
    rw [hfs1_fds_ne _ hne]
  have hfs_eq : fs1.stdin = os.fs.stdin ∧
      fs1.stdinQueue = os.fs.stdinQueue ∧ fs1.stdinPos = os.fs.stdinPos ∧
      fs1.stdinKind = os.fs.stdinKind ∧ fs1.stdoutKind = os.fs.stdoutKind ∧
      fs1.stderrKind = os.fs.stderrKind := by
    simp only [fs1, FsState.closeStdio, FsState.setFd, FsState.closeFd,
      FsState.stdin, FsState.stdinQueue, FsState.stdinPos,
      FsState.stdinKind, FsState.stdoutKind, FsState.stderrKind, and_self]
  have hfs_tree : fs1.tree = os.fs.tree := rfl
  have hfs_entries : fs1.entries = os.fs.entries := rfl
  have hcl' : fs1.stdioClosed = closed ||| (1#3 <<< fd.toNat) := by
    simp only [fs1, FsState.closeStdio, ProcFsState.closeStdio, hlt3, ↓reduceIte,
      FsState.stdioClosed, FsState.setFd, FsState.closeFd, ProcFsState.setSlot]
    exact congrArg (· ||| (1#3 <<< fd.toNat)) hcl
  have hcl0_eq : fs1.isStdioClosed 0#64 = os.fs.isStdioClosed 0#64 := by
    simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
    change (decide ((0#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) =
      (decide ((0#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1))
    rw [hcl', hcl]
    rcases hfd12 with rfl | rfl
    · have h : ∀ c : BitVec 3,
          (decide ((0#64 : BitVec 64).toNat < 3) && ((((c ||| (1#3 <<< (1#64 : BitVec 64).toNat)).toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) =
          (decide ((0#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
      exact h closed
    · have h : ∀ c : BitVec 3,
          (decide ((0#64 : BitVec 64).toNat < 3) && ((((c ||| (1#3 <<< (2#64 : BitVec 64).toNat)).toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) =
          (decide ((0#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
      exact h closed
  have hfs_struct : fs1.cwd = os.fs.cwd ∧ fs1.umask = os.fs.umask := by
    simp only [fs1, FsState.closeStdio, ProcFsState.closeStdio, hlt3, ↓reduceIte,
      FsState.cwd, FsState.umask, FsState.setFd, FsState.closeFd, ProcFsState.setSlot, and_self]
  have hfs' : DfracAgreePredOptRel (FsViewRel (os.setFs fs1))
      ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3 <<< fd.toNat) allBytes •
          LinuxMemFrag.fragChannelTrace evs) • frame).os.fsEntries := by
    have hviewEq : FsViewRel (os.setFs fs1) = FsViewRel os := by
      funext v; cases v <;> simp [FsViewRel, LinuxOsState.setFs, hfs_entries, hfs_tree,
        hfs_struct.1, hfs_struct.2]
    rw [hviewEq]; exact hfs
  refine ⟨hd, hc, ha, hbrk, hphys, ⟨fun _ => hinv1, ?_⟩, hfreeEq.symm ▸ hfdc, ?_, ?_, ?_, hfs', hvaS, hsa, hsas, hsm, hsp⟩
  · intro k x hkx
    change frame.os.fds k = some x at hkx
    have hnek : k ≠ fd := fun h => by subst h; rw [hfrFd] at hkx; cases hkx
    obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds.2 k x (by
      change ((LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k •
        ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes).os.fds k •
          (LinuxMemFrag.fragChannelTrace evs).os.fds k)) • frame.os.fds k = some x
      simp [LinuxMemFrag.fragFdOwn, LinuxMemFrag.fragStdinInteractive, LinuxMemFrag.fragChannelTrace,
        hne0, hnek, hkx]; rfl)
    exact ⟨hne0_k, hdq_x, e0, hag_x, fdsEntryRel_congr (hfs1_fds_ne k hnek) hs0⟩
  · change ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| (1#3 <<< fd.toNat)) allBytes).os.stdin •
      ((LinuxMemFrag.fragChannelTrace evs).os.stdin • frame.os.stdin))
    rw [hfrIn0]
    exact ⟨hfs_eq.2.2.2.1.symm ▸ hkIn, hfs_eq.2.2.2.2.1.symm ▸ hkOut, hfs_eq.2.2.2.2.2.symm ▸ hkErr, hcl',
      (fun ho => by
        change fs1.isStdioClosed 0#64 = false at ho
        rw [hcl0_eq] at ho
        obtain ⟨off0, hoff0, hget0⟩ := hfd0_imp ho
        exact ⟨off0, hoff0, (hfs1_fds_ne 0#64 hne0.symm).trans hget0⟩),
      (fun hcl0 => by
        change fs1.isStdioClosed 0#64 = true at hcl0
        rw [hcl0_eq] at hcl0
        exact (hfs1_fds_ne 0#64 hne0.symm).trans (hfd0_cl hcl0)),
      (fun ho1 => by
        change fs1.isStdioClosed 1#64 = false at ho1
        rcases hfd12 with rfl | rfl
        · have hb1 : fs1.isStdioClosed 1#64 = true := by
            simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
            change (decide ((1#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) = true
            rw [hcl']
            have h : ∀ c : BitVec 3, (decide ((1#64 : BitVec 64).toNat < 3) &&
              ((((c ||| (1#3 <<< (1#64 : BitVec 64).toNat)).toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) = true := by decide
            exact h closed
          rw [hb1] at ho1; cases ho1
        · have heq1 : fs1.isStdioClosed 1#64 = os.fs.isStdioClosed 1#64 := by
            simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
            change (decide ((1#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((1#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1))
            rw [hcl', hcl]
            have h : ∀ c : BitVec 3,
              (decide ((1#64 : BitVec 64).toNat < 3) && ((((c ||| (1#3 <<< (2#64 : BitVec 64).toNat)).toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((1#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
            exact h closed
          rw [heq1] at ho1
          obtain ⟨d, hd1, hk, hw⟩ := hfd1_imp ho1
          exact ⟨d, (hfs1_fds_ne 1#64 (by decide)).trans hd1, hk, hw⟩),
      (fun hc1 => by
        change fs1.isStdioClosed 1#64 = true at hc1
        rcases hfd12 with rfl | rfl
        · exact hfs1_fds_self
        · have heq1 : fs1.isStdioClosed 1#64 = os.fs.isStdioClosed 1#64 := by
            simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
            change (decide ((1#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((1#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1))
            rw [hcl', hcl]
            have h : ∀ c : BitVec 3,
              (decide ((1#64 : BitVec 64).toNat < 3) && ((((c ||| (1#3 <<< (2#64 : BitVec 64).toNat)).toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((1#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
            exact h closed
          rw [heq1] at hc1
          exact (hfs1_fds_ne 1#64 (by decide)).trans (hfd1_cl hc1)),
      (fun ho2 => by
        change fs1.isStdioClosed 2#64 = false at ho2
        rcases hfd12 with rfl | rfl
        · have heq2 : fs1.isStdioClosed 2#64 = os.fs.isStdioClosed 2#64 := by
            simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
            change (decide ((2#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((2#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1))
            rw [hcl', hcl]
            have h : ∀ c : BitVec 3,
              (decide ((2#64 : BitVec 64).toNat < 3) && ((((c ||| (1#3 <<< (1#64 : BitVec 64).toNat)).toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((2#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
            exact h closed
          rw [heq2] at ho2
          obtain ⟨d, hd2, hk, hw⟩ := hfd2_imp ho2
          exact ⟨d, (hfs1_fds_ne 2#64 (by decide)).trans hd2, hk, hw⟩
        · have hb2 : fs1.isStdioClosed 2#64 = true := by
            simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
            change (decide ((2#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) = true
            rw [hcl']
            have h : ∀ c : BitVec 3, (decide ((2#64 : BitVec 64).toNat < 3) &&
              ((((c ||| (1#3 <<< (2#64 : BitVec 64).toNat)).toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) = true := by decide
            exact h closed
          rw [hb2] at ho2; cases ho2),
      (fun hc2 => by
        change fs1.isStdioClosed 2#64 = true at hc2
        rcases hfd12 with rfl | rfl
        · have heq2 : fs1.isStdioClosed 2#64 = os.fs.isStdioClosed 2#64 := by
            simp only [FsState.isStdioClosed, ProcFsState.isStdioClosed]
            change (decide ((2#64 : BitVec 64).toNat < 3) && (((fs1.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((2#64 : BitVec 64).toNat < 3) && (((os.fs.stdioClosed.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1))
            rw [hcl', hcl]
            have h : ∀ c : BitVec 3,
              (decide ((2#64 : BitVec 64).toNat < 3) && ((((c ||| (1#3 <<< (1#64 : BitVec 64).toNat)).toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) =
              (decide ((2#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) := by decide
            exact h closed
          rw [heq2] at hc2
          exact (hfs1_fds_ne 2#64 (by decide)).trans (hfd2_cl hc2)
        · exact hfs1_fds_self),
      hfs_eq.2.2.1.symm ▸ hposEq,
      hfs_eq.1.symm ▸ hplen,
      hfs_eq.1.symm ▸ hdrop,
      hfs_eq.2.1.symm ▸ hq,
      (fun bs hbs => hall bs hbs)⟩
  · show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace evs).os.stdout • frame.os.stdout)
    rw [hfrOut]
    exact ⟨(fun b hb => by
      change (LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr = _ at hb
      rw [hfrErr] at hb; cases hb), hChEq⟩
  · show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr)
    rw [hfrErr]; trivial

/-- `close(fd)` on a dup'd `.stdio` descriptor `fd ≥ 3` (`desc.offset ≤ pos` when readable):
    consumes `fragFdOwn fd (.own 1) desc`, restores `fragFdCredit 1`, and returns `0#64`. -/
theorem linuxStep_close_stdio_dup {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execClose) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
        LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret = 0#64 ∧
        f = LinuxMemFrag.fragFdCredit 1 •
          LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  have hmaxF : FsState.maxOpenFds = 1024 := rfl
  have hslt := slt_zero32_false_of_ze64 hfd (by omega)
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hnot_lt3 : ¬ fd.toNat < 3 := by omega
  have hclStd : (os.fs.setFd fd none).closeStdio fd = os.fs.setFd fd none := by
    simp [FsState.closeStdio, ProcFsState.closeStdio, hnot_lt3]
  have heq : execClose env.abi args m os =
      SyscallResult.retVal m (os.setFs (os.fs.setFd fd none)) 0#64 := by
    unfold execClose
    simp only [hlu, hkind, hclStd]
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, rfl, rfl⟩
  intro frame hfr
  rw [← Iris.ORA.assoc] at hfr
  have hclosed := linuxMemRel_close_fd hrange hfr
  rwa [Iris.ORA.assoc] at hclosed

/-! ## 5. `fcntl` `F_DUPFD` / `F_DUPFD_CLOEXEC` on `stdin` (`fd = 0`) -/

/-- `fcntl(0, F_DUPFD | F_DUPFD_CLOEXEC, 3)` on open `stdin` (`fd = 0`): allocates a fresh
    descriptor `newFd ∈ [3, maxOpenFds)` from `fragFdCredit 1` with
    `desc = { stdioStdinFd off0 with cloexec := cmd == F_DUPFD_CLOEXEC_W32 }` (`off0 ≤ pos`). -/
theorem linuxStep_fcntl_dupfd_stdin_from3 {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hcmd : args.a1.truncate 32 = F_DUPFD_W32 ∨ args.a1.truncate 32 = F_DUPFD_CLOEXEC_W32)
    (harg : args.a2 = 3#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragFdCredit 1 •
        LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ∃ newFd : BitVec 64, ∃ off0 : Nat,
        ret = newFd ∧ 3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧
        off0 ≤ allBytes.elim pos List.length ∧
        f = LinuxMemFrag.fragFdOwn newFd (.own 1)
              { stdioStdinFd off0 with cloexec := args.a1.truncate 32 == F_DUPFD_CLOEXEC_W32 } •
            LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨fdNat, hrange, halloc, hnone⟩ := linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrel)
  obtain ⟨_, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full (linuxMemRel_mono_right hrel)
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, hoff0, hfd0⟩ := hfd0_imp hopen0
  have hslt0 : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  obtain ⟨slot, ofd, hlu, hsrc, hofd, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt0 (h0eq ▸ hfd0)
  have hnot_get : (args.a1.truncate 32 == F_GETFD_W32) = false := by
    rcases hcmd with h | h <;> (rw [h]; decide)
  have hnot_set : (args.a1.truncate 32 == F_SETFD_W32) = false := by
    rcases hcmd with h | h <;> (rw [h]; decide)
  have his_dup : (args.a1.truncate 32 == F_DUPFD_W32 || args.a1.truncate 32 == F_DUPFD_CLOEXEC_W32) = true := by
    rcases hcmd with h | h <;> (rw [h]; decide)
  have hmaxF : FsState.maxOpenFds = 1024 := rfl
  have harg_ok : ¬ ((args.a2.truncate 32).toNat ≥ FsState.maxOpenFds) := by
    rw [harg, hmaxF]; decide
  have halloc3 : os.fs.allocFdFrom (args.a2.truncate 32).toNat = some (BitVec.ofNat 64 fdNat) := by
    have h3 : (args.a2.truncate 32).toNat = 3 := by rw [harg]; decide
    rw [h3]; exact halloc
  have hkind_ofd : ofd.kind = .stdio := by
    have := congrArg FdEntry.kind hof; simpa [FdEntry.ofSlotOfd, stdioStdinFd] using this
  have hcr_ofd : ofd.accMode.canRead = true := by
    have := congrArg (fun d => d.accMode.canRead) hof
    simpa [FdEntry.ofSlotOfd, stdioStdinFd, FdAccessMode.canRead] using this
  have hdesc_eq : FdEntry.ofSlotOfd { ofd := slot.ofd, cloexec := args.a1.truncate 32 == F_DUPFD_CLOEXEC_W32 } ofd =
      { stdioStdinFd off0 with cloexec := args.a1.truncate 32 == F_DUPFD_CLOEXEC_W32 } := by
    cases slot; cases ofd; simp only [FdEntry.ofSlotOfd, stdioStdinFd] at hof ⊢; cases hof; rfl
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m (os.setFs (os.fs.dupSlot (BitVec.ofNat 64 fdNat) slot.ofd
        (args.a1.truncate 32 == F_DUPFD_CLOEXEC_W32)))
        (BitVec.ofNat 64 fdNat) := by
    unfold execFcntl
    simp only [hfd, hlu, hof, hnot_get, hnot_set, his_dup, harg_ok, halloc3,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [heq]
  have htoNat : (BitVec.ofNat 64 fdNat).toNat = fdNat := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_,
    BitVec.ofNat 64 fdNat, off0, rfl, by rw [htoNat]; exact hrange.1, by rw [htoNat]; exact hrange.2, hoff0, rfl⟩
  intro frame hfr
  dsimp only [SyscallResult.retVal]
  rw [← Iris.ORA.assoc] at hfr
  have hal := linuxMemRel_dup_stdin_fd (c := args.a1.truncate 32 == F_DUPFD_CLOEXEC_W32)
    hrange hnone hsrc hofd hkind_ofd hcr_ofd hfr
  rw [hdesc_eq] at hal
  rwa [Iris.ORA.assoc] at hal

/-- `fcntl(0, F_GETFL)` on open interactive `stdin` (`fd = 0`): preserves
    `fragStdinInteractive` and returns a non-negative 32-bit status flags word
    (`ret.toNat < 2 ^ 31` and `(ret.truncate 32).msb = false`). -/
theorem linuxStep_fcntl_getfl_stdin {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hcmd : args.a1.truncate 32 = F_GETFL_W32)
    (hlarge : env.abi.oLargefile.toNat < 2 ^ 31) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt0 : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt0 (h0eq ▸ hfd0)
  have hne1 : (F_GETFL_W32 == F_GETFD_W32) = false := by decide
  have hne2 : (F_GETFL_W32 == F_SETFD_W32) = false := by decide
  have hne3 : (F_GETFL_W32 == F_DUPFD_W32 || F_GETFL_W32 == F_DUPFD_CLOEXEC_W32) = false := by decide
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (stdioStatusFlags env.abi os.fs 0#64 (stdioStdinFd off0)) := by
    unfold execFcntl
    simp only [hfd, hcmd, hlu, h0eq, hof, hne1, hne2, hne3, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [heq]
  obtain ⟨hlt, hmsb⟩ := stdioStatusFlags_nonneg (fs := os.fs) (fd := 0#64) (desc := stdioStdinFd off0) hlarge
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, hlt, hmsb, rfl⟩

/-- `fcntl(0, F_GETFL)` on open interactive `.pipe` `stdin` (`fd = 0`): returns a non-negative
    32-bit status flags word (either `0#64` or inherited `stdinFlags` such as `O_NONBLOCK`,
    `fs/pipe.c:1028`). -/
theorem linuxStep_fcntl_getfl_stdin_pipe {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (hfd : args.a0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3)
    (hcmd : args.a1.truncate 32 = F_GETFL_W32) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execFcntl) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue .pipe kOut kErr closed allBytes)
      onExit onOom
      (fun ret f => ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false ∧
        f = LinuxMemFrag.fragStdinInteractive pos avail queue .pipe kOut kErr closed allBytes) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hkIn, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full hrel
  have hopen0 : os.fs.isStdioClosed 0#64 = false :=
    isStdioClosed_eq_false_of_mask hcl (.inl rfl) (by simpa using hopen)
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hopen0
  have hslt0 : (0#32 : BitVec 32).slt 0#32 = false := by decide
  have h0eq : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
  obtain ⟨slot, ofd, hlu, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds hslt0 (h0eq ▸ hfd0)
  have hne1 : (F_GETFL_W32 == F_GETFD_W32) = false := by decide
  have hne2 : (F_GETFL_W32 == F_SETFD_W32) = false := by decide
  have hne3 : (F_GETFL_W32 == F_DUPFD_W32 || F_GETFL_W32 == F_DUPFD_CLOEXEC_W32) = false := by decide
  have heq : execFcntl env.abi args m os =
      SyscallResult.retVal m os (stdioStatusFlags env.abi os.fs 0#64 (stdioStdinFd off0)) := by
    unfold execFcntl
    simp only [hfd, hcmd, hlu, h0eq, hof, hne1, hne2, hne3, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [heq]
  have hsk : os.fs.stdioKindOf 0#64 (stdioStdinFd off0) = .pipe :=
    stdioKindOf_read_eq rfl hkIn
  have hlt : (stdioStatusFlags env.abi os.fs 0#64 (stdioStdinFd off0)).toNat < 2 ^ 31 := by
    unfold stdioStatusFlags
    rw [hsk]
    dsimp only [stdioStdinFd, FdAccessMode.canRead]
    cases hfl : os.fs.stdinFlags with
    | some fl =>
      simp only [↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      have hfl_lt := fl.isLt
      rw [Nat.mod_eq_of_lt (by omega)]; exact hfl_lt
    | none =>
      simp only [↓reduceIte]; decide
  have hmsb : ((stdioStatusFlags env.abi os.fs 0#64 (stdioStdinFd off0)).truncate 32).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, fun _ h => h, hlt, hmsb, rfl⟩

/-! ## 6. Interactive `read` on Dup'd `.stdio` (`fd ≥ 3`) -/

theorem linuxMemRel_upd_stdinInteractive_dup_read
    {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {fd : BitVec 64} {desc : FdEntry}
    {pos pos' : Nat} {avail avail' chunk stdin' : List (BitVec 8)}
    {queue queue' : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    {frame : LinuxMemFrag}
    (hpos_le : pos ≤ pos')
    (hplen' : pos' ≤ stdin'.length)
    (hdrop' : stdin'.drop pos' = avail')
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          (LinuxMemFrag.fragChannelTrace evs • frame))))
    (hall' : stdin' ++ queue'.flatten = os.fs.allStdin := by rfl) :
    LinuxMemRel cfg m
      ((os.setFs ((os.fs.setStdinState stdin' queue' pos').setFd fd
        (some { desc with offset := pos' }))).appendTrace (TraceEvent.ofStdinBytes chunk))
      (LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := pos' } •
        (LinuxMemFrag.fragStdinInteractive pos' avail' queue' kIn kOut kErr closed allBytes •
          (LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte) • frame))) := by
  have hinv : FsOfdInv os.fs := linuxMemRel_fsOfdInv_of_fdOwn (linuxMemRel_mono_left hrel)
  obtain ⟨hne0, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  have hfd_lt_max := linuxMemRel_fd_lt_maxOpenFds (linuxMemRel_mono_left hrel)
  have hfrFd : frame.os.fds fd = none := by
    have h := frame_fds_none_of_own_left hne0 hrel
    exact h
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  have hsi' : ExclOptRel (StdinViewRel os _)
      ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes).os.stdin •
        ((LinuxMemFrag.fragChannelTrace evs).os.stdin • frame.os.stdin)) := hsi
  obtain ⟨hfrIn, hk1, hk2, hk3, hcl, hfd0_imp, hfd0_cl, hfd1_imp, hfd1_cl, hfd2_imp, hfd2_cl, _, _, _, _, hall⟩ :=
    LinuxMem.exclOptRel_op_some_frame_none hsi'
  have hfrIn0 : frame.os.stdin = none := hfrIn
  have hso' : ExclOptRel (StdoutViewRel os ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr))
      ((LinuxMemFrag.fragChannelTrace evs).os.stdout • frame.os.stdout) := hso
  obtain ⟨hfrOut, _, hChEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hso'
  have hse' : ExclOptRel (StderrViewRel os) ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr) := hse
  obtain ⟨hfrErr, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hse'
  let fs1 := os.fs.setStdinState stdin' queue' pos'
  have hinv1 : FsOfdInv fs1 := fsOfdInv_setStdinState hinv stdin' queue' pos'
  have hfd_1 : fs1.fds fd = some { desc with offset := off' } := hsfd
  let fs' := fs1.setFd fd (some { desc with offset := pos' })
  have hinv' : FsOfdInv fs' := fsOfdInv_setFd_existing hinv1 hfd_1 _ (fun h => h)
  have hfreeEq : freeDynamicFds fs' = freeDynamicFds os.fs :=
    freeDynamicFds_setFd_some_existing hinv1 hfd_1 _ hinv'
  refine ⟨hd, hc, ha, hbrk, hphys, ⟨fun _ => hinv', ?_⟩, hfreeEq.symm ▸ hfdc, ?_, ?_, ?_,
    fsViewRel_setFs_congr (fs_setFd_tree fs1 ..) (fs_setFd_cwd fs1 ..) (fs_setFd_umask fs1 ..) hfs,
    hva, hsa, hsas, hsm, hsp⟩
  · intro k x hkx
    by_cases hk : k = fd
    · subst hk
      change (LinuxMemFrag.fragFdOwn k (.own 1) { desc with offset := pos' }).os.fds k •
        ((LinuxMemFrag.fragStdinInteractive pos' avail' queue' kIn kOut kErr closed allBytes).os.fds k •
          ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.fds k • frame.os.fds k)) = some x at hkx
      rw [show (LinuxMemFrag.fragFdOwn k (.own 1) { desc with offset := pos' }).os.fds k =
            some (.own 1, Iris.toAgree ⟨{ desc with offset := pos' }⟩) by
          simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0], hfrFd] at hkx
      injection hkx with hx; subst hx
      exact ⟨⟨hne0, hfd_lt_max⟩, Iris.DFrac.valid_own_one, { desc with offset := pos' }, rfl,
        fdsEntryRel_of_eq (fs_fds_setFd_self fs1 ..)⟩
    · obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds.2 k x (by
        change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k •
          ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes).os.fds k •
            ((LinuxMemFrag.fragChannelTrace evs).os.fds k • frame.os.fds k)) = some x
        change (LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := pos' }).os.fds k •
          ((LinuxMemFrag.fragStdinInteractive pos' avail' queue' kIn kOut kErr closed allBytes).os.fds k •
            ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.fds k • frame.os.fds k)) = some x at hkx
        simp [LinuxMemFrag.fragFdOwn, LinuxMemFrag.fragStdinInteractive, LinuxMemFrag.fragChannelTrace,
          hne0, hk] at hkx ⊢; exact hkx)
      exact ⟨hne0_k, hdq_x, e0, hag_x, fs_fds_setFd_stdio_read_entryRel hinv1 hk hfd_1 rfl hs0⟩
  · change ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive pos' avail' queue' kIn kOut kErr closed allBytes).os.stdin •
      ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stdin • frame.os.stdin))
    rw [hfrIn0]
    exact ⟨(fs_setFd_stdinKind fs1 ..).trans hk1, (fs_setFd_stdoutKind fs1 ..).trans hk2,
      (fs_setFd_stderrKind fs1 ..).trans hk3, (fs_setFd_stdioClosed fs1 ..).trans hcl,
      (fun ho => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs] at ho
        rw [fs_setFd_isStdioClosed fs1] at ho
        obtain ⟨off0, hoff0, hget0⟩ := hfd0_imp ho
        obtain ⟨off0', hoff0_eq, hget0'⟩ :=
          fs_fds_setFd_stdio_zero_of_ne (d := { desc with offset := pos' }) hne0.symm hfd_1 rfl hget0
        refine ⟨off0', ?_, hget0'⟩
        rcases hoff0_eq with h0 | h0
        · rw [h0]
          cases allBytes with
          | none => exact Nat.le_trans hoff0 hpos_le
          | some bs => exact hoff0
        · rw [h0]
          cases allBytes with
          | none => exact Nat.le_refl _
          | some bs =>
            have hbs : os.fs.allStdin = bs := hall bs rfl
            have hlen : bs.length = stdin'.length + queue'.flatten.length := by
              rw [← hbs, ← hall', List.length_append]
            change pos' ≤ bs.length; omega),
      (fun hcl0 => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs] at hcl0
        rw [fs_setFd_isStdioClosed fs1] at hcl0
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd0_cl hcl0)),
      (fun ho1 => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs] at ho1
        rw [fs_setFd_isStdioClosed fs1] at ho1
        obtain ⟨d, hd_get, hdk, hdw⟩ := hfd1_imp ho1
        obtain ⟨d', hd', hdk', hdw'⟩ :=
          fs_fds_setFd_stdio_preserve_some (d := { desc with offset := pos' }) hinv1 hfd_1 rfl hd_get
        exact ⟨d', hd', hdk'.trans hdk, hdw' ▸ hdw⟩),
      (fun hc1 => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs] at hc1
        rw [fs_setFd_isStdioClosed fs1] at hc1
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd1_cl hc1)),
      (fun ho2 => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs] at ho2
        rw [fs_setFd_isStdioClosed fs1] at ho2
        obtain ⟨d, hd_get, hdk, hdw⟩ := hfd2_imp ho2
        obtain ⟨d', hd', hdk', hdw'⟩ :=
          fs_fds_setFd_stdio_preserve_some (d := { desc with offset := pos' }) hinv1 hfd_1 rfl hd_get
        exact ⟨d', hd', hdk'.trans hdk, hdw' ▸ hdw⟩),
      (fun hc2 => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs] at hc2
        rw [fs_setFd_isStdioClosed fs1] at hc2
        exact fs_fds_setFd_stdio_preserve_none hinv1 hfd_1 _ (hfd2_cl hc2)),
      fs_setFd_stdinPos fs1 ..,
      by dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs]; rw [fs_setFd_stdin fs1]; exact hplen',
      by dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs]; rw [fs_setFd_stdin fs1]; exact hdrop',
      fs_setFd_stdinQueue fs1 ..,
      (fun bs hbs => by
        dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs]
        rw [fs_setFd_allStdin fs1]
        change stdin' ++ queue'.flatten = bs
        rw [hall']; exact hall bs hbs)⟩
  · change ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stdout • frame.os.stdout)
    rw [hfrOut]
    refine ⟨(fun b hb => by
      change (LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stderr • frame.os.stderr = _ at hb
      rw [hfrErr] at hb; cases hb), ?_⟩
    show stdioChannelTrace (os.trace ++ TraceEvent.ofStdinBytes chunk) = evs ++ chunk.map .stdinByte
    rw [stdioChannelTrace_append, hChEq, stdioChannelTrace_ofStdinBytes]
  · change ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stderr • frame.os.stderr)
    rw [hfrErr]; trivial

@[expose] def interactiveReadStdin (stdin avail : List (BitVec 8)) (queue : List (List (BitVec 8))) (n : Nat) :
    List (BitVec 8) :=
  if (avail.isEmpty && decide (n > 0)) = true then
    match queue with
    | nc :: _ => stdin ++ nc
    | [] => stdin
  else stdin

theorem interactiveReadStdin_allStdin_eq {stdin avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {n : Nat} :
    interactiveReadStdin stdin avail queue n ++ (interactiveReadStep avail queue n).2.2.flatten =
      stdin ++ queue.flatten := by
  unfold interactiveReadStdin interactiveReadStep
  by_cases he : (avail.isEmpty && decide (n > 0)) = true
  · simp only [he, ↓reduceIte]
    cases queue with
    | nil => simp
    | cons nc rest => simp [List.append_assoc]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]

/-- Helper: execute one clamped `AsmCore.execRead` step on any readable `.stdio` descriptor
    (either `fd = 0` or dup'd `fd ≥ 3`) in interactive mode. -/
theorem execRead_stdio_interactive_step
    {env : LinuxSyscallEnv} {args : SyscallArgs} {m : Memory} {os : LinuxOsState}
    {fd : BitVec 64} {desc : FdEntry}
    {avail : List (BitVec 8)} {queue : List (List (BitVec 8))} {pos bufLen : Nat}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcnt : args.a2.toNat = bufLen)
    (hnotgt : ¬ args.a1.toNat + bufLen > env.abi.userVaLimit.toNat)
    (hsfd : os.fs.fds fd = some desc)
    (hkind : desc.kind = .stdio)
    (hread : desc.accMode.canRead = true)
    (hposEq : os.fs.stdinPos = pos)
    (hdrop : os.fs.stdin.drop pos = avail)
    (hq : os.fs.stdinQueue = queue)
    (hcw : m.canWrite args.a1 (interactiveReadStep avail queue (min bufLen MAX_RW_COUNT)).1.length = true) :
    let n := min bufLen MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let _avail' := res.2.1
    let queue' := res.2.2
    let stdin' := interactiveReadStdin os.fs.stdin avail queue n
    AsmCore.execRead env.abi args m os =
      if (avail.isEmpty && decide (n > 0)) && queue.isEmpty then
        SyscallResult.retVal m os 0#64
      else
        SyscallResult.retVal
          (m.writeBytes args.a1 chunk)
          ((os.setFs ((os.fs.setStdinState stdin' queue' (pos + chunk.length)).setFd fd
            (some { desc with offset := pos + chunk.length }))).appendTrace (TraceEvent.ofStdinBytes chunk))
          (BitVec.ofNat 64 chunk.length) := by
  intro n res chunk avail' queue' stdin'
  have hslt := slt_zero32_false_of_ze64 hfd hfd_lt
  have hlu := fs_lookupFd_eq_ok_of_fds hfd hslt hsfd
  have hdir : (desc.kind == .localDir) = false := by rw [hkind]; decide
  have hopath : (desc.kind == .oPath) = false := by rw [hkind]; decide
  have hlf : (desc.kind == .localFile) = false := by rw [hkind]; decide
  have hmf : (desc.kind == .memfd) = false := by rw [hkind]; decide
  have hst : (desc.kind == .stdio) = true := by rw [hkind]; decide
  unfold AsmCore.execRead
  simp only [Bool.or_true, Bool.false_or,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlu, hdir, hopath, hlf, hmf, hst,
    hread, hcnt, hnotgt, decide_false, hposEq, hdrop, hq]
  have hn_eq : min bufLen MAX_RW_COUNT = n := rfl
  by_cases he : (avail.isEmpty && decide (n > 0)) = true
  · have he_cond : (avail.isEmpty && decide (min bufLen MAX_RW_COUNT > 0)) = true := he
    simp only [he, he_cond, ↓reduceIte, Bool.true_and]
    cases queue with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hcw0 : m.canWrite args.a1 0 = true := by
        have hch0 : (interactiveReadStep avail [] n).1 = [] := by simp [interactiveReadStep, he]
        simpa [n, hch0] using hcw
      simp only [hcw0, ↓reduceIte]
    | cons nc rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hch : chunk = nc.take n := by simp [chunk, res, interactiveReadStep, he]
      have hq' : queue' = rest := by simp [queue', res, interactiveReadStep, he]
      have hst' : stdin' = os.fs.stdin ++ nc := by simp [stdin', interactiveReadStdin, he]
      have hcw' : m.canWrite args.a1 chunk.length = true := hcw
      rw [hn_eq, hst', hq', ← hch]
      simp only [hcw', ↓reduceIte]
  · have he_cond : (avail.isEmpty && decide (min bufLen MAX_RW_COUNT > 0)) = false := by
      cases h : (avail.isEmpty && decide (n > 0)) <;> simp_all [n]
    simp only [he, he_cond, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    have hch : chunk = avail.take n := by simp [chunk, res, interactiveReadStep, he]
    have hq' : queue' = queue := by simp [queue', res, interactiveReadStep, he]
    have hst' : stdin' = os.fs.stdin := by simp [stdin', interactiveReadStdin, he]
    have hcw' : m.canWrite args.a1 chunk.length = true := hcw
    rw [hn_eq, hst', hq', ← hch]
    have hst_eq : os.fs.setStdinPos (pos + chunk.length) =
        os.fs.setStdinState os.fs.stdin queue (pos + chunk.length) := by
      rw [← hq]; rfl
    simp only [hcw', ↓reduceIte, hst_eq]

/-- Clamped interactive `read(fd, buf, bufLen)` on a dup'd `.stdio` `stdin` descriptor `fd ≥ 3`
    (`desc.kind = .stdio`, `desc.accMode.canRead = true`, `desc.offset ≤ pos`). -/
theorem linuxStep_read_stdio_dup_interactive_clamped {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {fd : BitVec 64} {desc : FdEntry}
    {pos bufLen : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hread : desc.accMode.canRead = true)
    (hcnt : args.a2.toNat = bufLen)
    (hzero : bufLen = 0 → args.a1.toNat ≤ env.cfg.vaLimit) :
    let n := min bufLen MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    let newOff := if (avail.isEmpty && decide (n > 0)) && queue.isEmpty then desc.offset else pos + chunk.length
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragPtsToUninit args.a1 bufLen •
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            LinuxMemFrag.fragChannelTrace evs)))
      onExit onOom
      (fun ret f => ret = BitVec.ofNat 64 chunk.length ∧
        f = LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
              (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) •
                (LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := newOff } •
                  (LinuxMemFrag.fragStdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes •
                    LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte))))) := by
  intro n res chunk avail' queue' newOff
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have huRel := linuxMemRel_mono_left hrel
  have hlen64 := linuxMemRel_ptsToUninit_len_le huRel
  have hcwFull := (linuxMemRel_ptsToUninit_canWrite huRel).2
  obtain ⟨_, _, hrelE⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  obtain ⟨off', hsfd⟩ := fdsEntryRel_exists_offset hrelE
  obtain ⟨_, _, _, _, _, _, hposEq, hplen, hdrop, hq⟩ :=
    linuxMemRel_stdinInteractive_full (linuxMemRel_mono_left (linuxMemRel_mono_right (linuxMemRel_mono_right hrel)))
  have hvaLe : args.a1.toNat + bufLen ≤ env.cfg.vaLimit := by
    by_cases hz : bufLen = 0
    · have h0 := hzero hz; omega
    · exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva (Nat.pos_of_ne_zero hz) hlen64 hcwFull
  have hnotgt : ¬ args.a1.toNat + bufLen > env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; omega
  have hchunkLe : chunk.length ≤ bufLen := by
    dsimp only [chunk, res, interactiveReadStep]
    by_cases he : (avail.isEmpty && decide (n > 0)) = true
    · simp only [he, ↓reduceIte]
      cases queue with
      | nil => simp
      | cons nc _ => simp only [List.length_take]; dsimp only [n]; omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_take]; dsimp only [n]; omega
  have hsplitU : LinuxMemFrag.fragPtsToUninit args.a1 bufLen =
      LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
        LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) := by
    have h := linuxFragPtsToUninit_add (addr := args.a1) (n1 := chunk.length) (n2 := bufLen - chunk.length) (by omega)
    rwa [Nat.add_sub_of_le hchunkLe] at h
  have hcwChunk : m.canWrite args.a1 chunk.length = true :=
    (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left (hsplitU ▸ huRel))).2
  have hstep := execRead_stdio_interactive_step (desc := { desc with offset := off' })
    hfd hfd_lt hcnt hnotgt hsfd hkind hread hposEq hdrop hq hcwChunk
  dsimp only [] at hstep
  rw [hstep]
  by_cases heq_eof : ((avail.isEmpty && decide (min bufLen MAX_RW_COUNT > 0)) && queue.isEmpty) = true
  · simp only [heq_eof, ↓reduceIte]
    have h1 := (Bool.and_eq_true _ _).mp heq_eof
    have hqNil : queue = [] := List.isEmpty_iff.mp h1.2
    have heTrue : (avail.isEmpty && decide (n > 0)) = true := h1.1
    have havNil : avail = [] := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp heTrue).1
    have hresEq : res = ([], [], []) := by simp [res, interactiveReadStep, heTrue, hqNil]
    have hchNil : chunk = [] := congrArg Prod.fst hresEq
    have hav' : avail' = [] := congrArg (fun x => x.2.1) hresEq
    have hq' : queue' = [] := congrArg (fun x => x.2.2) hresEq
    have hnewOffEq : newOff = desc.offset := by
      dsimp only [newOff]; rw [heTrue, hqNil]; rfl
    have hret0 : (SyscallResult.retVal m os 0#64).ret = BitVec.ofNat 64 chunk.length := by
      rw [hchNil]; rfl
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, _, ?_, hret0, rfl⟩
    intro frame hfr
    have hrel' : LinuxMemRel env.cfg m os
        (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
          (LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) •
            (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
              (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
                (LinuxMemFrag.fragChannelTrace evs • frame))))) := by
      rw [hsplitU] at hfr
      rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc] at hfr
      exact hfr
    have hwb := linuxMemRel_upd_uninit_writeBytes (newBs := chunk) hrel'
    have hwbNil : m.writeBytes args.a1 [] = m := rfl
    rw [hchNil, hwbNil] at hwb
    rw [hnewOffEq, hchNil, hav', hq']
    rw [havNil, hqNil] at hwb
    have hdescEq : ({ desc with offset := desc.offset } : FdEntry) = desc := rfl
    rw [hdescEq]
    simp only [List.length_nil, Nat.add_zero, List.map_nil, List.append_nil]
    rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]
    exact hwb
  · simp only [heq_eof, Bool.false_eq_true, ↓reduceIte]
    have hnewOffEq : newOff = pos + chunk.length := by
      dsimp only [newOff]
      have hfalse : ((avail.isEmpty && decide (n > 0)) && queue.isEmpty) = false := by
        cases h0 : ((avail.isEmpty && decide (n > 0)) && queue.isEmpty)
        · rfl
        · exact False.elim (heq_eof h0)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [hnewOffEq]
    refine ⟨LinuxMem.writeBytes_keepsFrozen hcwChunk, rfl, rfl, rfl,
      LinuxMem.writeBytes_userVaMapped hva args.a1 chunk, hsig, _, ?_, rfl, rfl⟩
    intro frame hfr
    let remU := LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length)
    have h1 : LinuxMemRel env.cfg m os
        (LinuxMemFrag.fragPtsToUninit args.a1 chunk.length •
          (remU • (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragChannelTrace evs • frame))))) := by
      rw [hsplitU] at hfr
      rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc] at hfr
      exact hfr
    have h2 := linuxMemRel_upd_uninit_writeBytes (newBs := chunk) h1
    have hperm_in : ∀ (a b c d e f : LinuxMemFrag),
        a • (b • (c • (d • (e • f)))) = c • (d • (e • (a • (b • f)))) := by
      intro a b c d e f
      rw [Iris.ORA.assoc (x := a) (y := b),
          Iris.ORA.assoc (x := c) (y := d),
          Iris.ORA.assoc (x := c • d) (y := e),
          Iris.ORA.assoc (x := a • b) (y := (c • d) • e),
          Iris.ORA.comm (x := a • b) (y := (c • d) • e),
          ← Iris.ORA.assoc (x := (c • d) • e), ← Iris.ORA.assoc (x := c • d),
          ← Iris.ORA.assoc (x := c), ← Iris.ORA.assoc (x := a)]
    have h3 := (hperm_in _ _ _ _ _ _) ▸ h2
    have hplen_drop :
        let stdin' := interactiveReadStdin os.fs.stdin avail queue n
        pos + chunk.length ≤ stdin'.length ∧ stdin'.drop (pos + chunk.length) = avail' := by
      dsimp only [interactiveReadStdin]
      by_cases he : (avail.isEmpty && decide (n > 0)) = true
      · simp only [he, ↓reduceIte]
        cases hq_eq : queue with
        | nil =>
          exfalso; apply heq_eof
          rw [hq_eq]; exact (Bool.and_eq_true _ _).mpr ⟨he, rfl⟩
        | cons nc rest =>
          have havNil : avail = [] := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp he).1
          have hposEqLen : pos = os.fs.stdin.length := by
            have : os.fs.stdin.length - pos = 0 := by rw [← List.length_drop, hdrop, havNil]; rfl
            omega
          have hchEq : chunk = nc.take n := by simp [chunk, res, interactiveReadStep, he, hq_eq]
          have hav'Eq : avail' = nc.drop chunk.length := by simp [avail', res, interactiveReadStep, he, hq_eq, hchEq]
          refine ⟨?_, ?_⟩
          · rw [List.length_append, hposEqLen, hchEq, List.length_take]; omega
          · rw [hposEqLen, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
              List.nil_append, Nat.add_sub_cancel_left, hav'Eq]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        have hchEq : chunk = avail.take n := by simp [chunk, res, interactiveReadStep, he]
        have hav'Eq : avail' = avail.drop chunk.length := by simp [avail', res, interactiveReadStep, he, hchEq]
        refine ⟨?_, ?_⟩
        · have hlenAv : avail.length = os.fs.stdin.length - pos := by rw [← hdrop, List.length_drop]
          rw [hchEq, List.length_take]; omega
        · rw [← List.drop_drop, hdrop, hav'Eq]
    have h4 := linuxMemRel_upd_stdinInteractive_dup_read (chunk := chunk) (queue' := queue')
      (Nat.le_add_right pos chunk.length) hplen_drop.1 hplen_drop.2 h3
      (by
        change interactiveReadStdin os.fs.stdin avail queue n ++ queue'.flatten =
          os.fs.stdin ++ os.fs.stdinQueue.flatten
        rw [hq]; exact interactiveReadStdin_allStdin_eq)
    have h5 := (hperm_in _ _ _ _ _ _).symm ▸ h4
    dsimp only [SyscallResult.retVal]
    rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]
    exact h5

end AtomSep
