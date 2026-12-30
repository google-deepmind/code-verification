/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Core.MtWp
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Linux `eventfd2` & `epoll` Syscall Rules (`ProofLib.Arm64.Concurrent.Lib.EventpollSyscalls`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Dispatch, invariant, and unified `MtWpUnified` (`wpOneStepModeStop .tot`) step rules
  for Linux AArch64 `eventfd2` (`19`), `epoll_create1` (`20`), `epoll_ctl` (`21`), `epoll_pwait`
  (`22`), and non-blocking `eventfd` `read`/`write` under `Program.pureMem`:
  1. **Standard dispatch & `MtSvcStep` reduction**: `syscall_standard_{eventfd2,epoll_create1,
     epoll_ctl,epoll_pwait,read,write}` and `mtSvcStep_pureMem_of_nonSpecial`.
  2. **Pure `eventfd`/`epoll` invariants**: `execEventfdRead_count_ne_max`,
     `execEventfdWrite_count_ne_max`, and `validEpollBatch_singleton_eventfd_epollin`.
  3. **Thread-independent FD ownership**: `mtFdOwn`, `mtFdCredit`, `mtStdin`,
     `mtFdCredit_add`, and `mtFdOwn_op_dfrac`.
  4. **Unified single-step `SVC #0` rules**: `wpOneStep_eventfd2`, `wpOneStep_epoll_create1`,
     `wpOneStep_epoll_ctl_add_eventfd`, `wpOneStep_eventfd_write_nonblock`,
     `wpOneStep_eventfd_read_nonblock`, and `wpOneStep_epoll_pwait_singleton_eventfd`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AsmCore.Process
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs MachineFrag MachineRelProp UserVaMapped
  LinuxMemFrag LinuxMemRel
  fragRegs fragCodeAt fragPtsTo fragPtsToUninit fragFdOwn fragFdCredit fragStdin
  linuxMemRel_mono_left linuxMemRel_mono_right
  linuxMemRel_fd_eq linuxMemRel_fd_eq_of_ne_stdio linuxMemRel_fd_lt_maxOpenFds linuxMemRel_allocFd_of_fdCredit
  linuxMemRel_stdin_noClosedStdio allocFdFrom_zero_eq_allocFd_of_noClosed
  linuxMemRel_alloc_fd linuxMemRel_ptsTo_canRead linuxMemRel_ptsTo_bytes
  linuxMemRel_ptsTo_canWrite_full linuxMemRel_upd_ptsTo_writeBytes
  linuxMemRel_ptsToUninit_canWrite linuxMemRel_upd_uninit_writeBytes)
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI Iris.View

/-! ## 1. `Syscall.standard` Dispatch & `MtSvcStep` Reduction -/

private theorem syscall_standard_of_find_local {s sRaw : Arm64.State} {nr : BitVec 64}
    {rel : Arm64.Syscall.SyscallRel}
    (hx8 : s.readReg64 Reg.x8 = nr)
    (hfind : Arm64.Syscall.standardTable.find? (·.1 == nr) = some (nr, rel)) :
    Arm64.Syscall.standard s sRaw ↔ rel s sRaw := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch
  rw [hx8, hfind]

/-- `Syscall.standard` dispatches `SYS_EVENTFD2` (`19`) deterministically to `execEventfd2`. -/
theorem syscall_standard_eventfd2 {s s' : Arm64.State}
    (hx8 : s.readReg64 Reg.x8 = SYS_EVENTFD2) :
    Arm64.Syscall.standard s s' ↔ s' = execEventfd2 s :=
  syscall_standard_of_find_local hx8 rfl

/-- `Syscall.standard` dispatches `SYS_EPOLL_CREATE1` (`20`) deterministically to
    `execEpollCreate1`. -/
theorem syscall_standard_epoll_create1 {s s' : Arm64.State}
    (hx8 : s.readReg64 Reg.x8 = SYS_EPOLL_CREATE1) :
    Arm64.Syscall.standard s s' ↔ s' = execEpollCreate1 s :=
  syscall_standard_of_find_local hx8 rfl

/-- `Syscall.standard` dispatches `SYS_EPOLL_CTL` (`21`) deterministically to `execEpollCtl`. -/
theorem syscall_standard_epoll_ctl {s s' : Arm64.State}
    (hx8 : s.readReg64 Reg.x8 = SYS_EPOLL_CTL) :
    Arm64.Syscall.standard s s' ↔ s' = execEpollCtl s :=
  syscall_standard_of_find_local hx8 rfl

/-- `Syscall.standard` dispatches `SYS_EPOLL_PWAIT` (`22`) relationally to `execEpollPwaitRel`. -/
theorem syscall_standard_epoll_pwait {s s' : Arm64.State}
    (hx8 : s.readReg64 Reg.x8 = SYS_EPOLL_PWAIT) :
    Arm64.Syscall.standard s s' ↔ execEpollPwaitRel s s' :=
  syscall_standard_of_find_local hx8 rfl

/-- `Syscall.standard` dispatches `SYS_READ` (`63`) relationally to `execReadRel`. -/
theorem syscall_standard_read {s s' : Arm64.State}
    (hx8 : s.readReg64 Reg.x8 = SYS_READ) :
    Arm64.Syscall.standard s s' ↔ execReadRel s s' :=
  syscall_standard_of_find_local hx8 rfl

/-- `Syscall.standard` dispatches `SYS_WRITE` (`64`) deterministically to `execWrite`. -/
theorem syscall_standard_write {s s' : Arm64.State}
    (hx8 : s.readReg64 Reg.x8 = SYS_WRITE) :
    Arm64.Syscall.standard s s' ↔ s' = execWrite s :=
  syscall_standard_of_find_local hx8 rfl

/-- Any non-threading, non-signal syscall delegates directly through `evalSvcRel Syscall.standard`
    in `MtSvcStep Program.pureMem`. -/
theorem mtSvcStep_pureMem_of_nonSpecial {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (hns : isMtSpecialSyscall ((ms.toThreadSingle ts).readReg64 Reg.x8) = false)
    (hnot_rtsig : (ms.toThreadSingle ts).readReg64 Reg.x8 ≠ SYS_RT_SIGACTION)
    (hnot_mask : (ms.toThreadSingle ts).readReg64 Reg.x8 ≠ SYS_RT_SIGPROCMASK := by decide)
    (hmono : ms.shared.monoNs = none := by rfl) :
    MtSvcStep Program.pureMem ms tid ts ms' ↔
      ∃ s', evalSvcRel Arm64.Syscall.standard (ms.toThreadSingle ts) s' ∧
        ms' = ms.applyThreadSingle tid ts s' none true := by
  rw [isMtSpecialSyscall_eq] at hns
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns
  rcases hns with ⟨⟨⟨⟨⟨⟨⟨⟨hc, he⟩, heg⟩, hgt⟩, hst⟩, hf⟩, htk⟩, htg⟩, hsr⟩
  unfold MtSvcStep
  dsimp only [Program.pureMem, Program.pureWithSvc]
  simp only [beq_eq_false_iff_ne.mpr hc, beq_eq_false_iff_ne.mpr he,
    beq_eq_false_iff_ne.mpr heg, beq_eq_false_iff_ne.mpr hgt,
    beq_eq_false_iff_ne.mpr hst, beq_eq_false_iff_ne.mpr hf,
    beq_eq_false_iff_ne.mpr htk, beq_eq_false_iff_ne.mpr htg, beq_eq_false_iff_ne.mpr hsr,
    beq_eq_false_iff_ne.mpr hnot_mask, beq_eq_false_iff_ne.mpr hnot_rtsig,
    hmono, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. Pure `eventfd` & `epoll` Semantic Invariants -/

/-- Userspace `eventfd` `read` always preserves `count ≠ ULLONG_MAX`. -/
theorem execEventfdRead_count_ne_max {abi : AsmCore.SyscallAbi} {bufPtr count fd : BitVec 64}
    {desc : FdEntry} {efd : EventfdDesc} {mem : Memory} {os : LinuxOsState}
    (hdesc : os.fs.fds fd = some desc)
    (hkind : desc.kind = FdKind.eventfd efd)
    (hmax : efd.count ≠ 0xffffffffffffffff#64) :
    ∀ e' efd',
      (AsmCore.execEventfdRead abi bufPtr count fd desc efd mem os).os.fs.fds fd = some e' →
      e'.kind = FdKind.eventfd efd' →
      efd'.count ≠ 0xffffffffffffffff#64 := by
  intro e' efd' hfd' hk'
  have hkeep : ∀ r : AsmCore.SyscallResult, r.os = os → r.os.fs.fds fd = some e' →
      efd'.count ≠ 0xffffffffffffffff#64 := by
    intro r hos hr; rw [hos, hdesc] at hr; cases hr; rw [hkind] at hk'; cases hk'; exact hmax
  unfold AsmCore.execEventfdRead at hfd'
  dsimp only at hfd'
  split at hfd'
  · exact hkeep _ rfl hfd'
  · split at hfd'
    · exact hkeep _ rfl hfd'
    · split at hfd'
      · exact hkeep _ rfl hfd'
      · split at hfd'
        · split at hfd'
          · exact hkeep _ rfl hfd'
          · exact hkeep _ rfl hfd'
        · split at hfd'
          · simp only [AsmCore.SyscallResult.retVal, LinuxOsState.setFs,
              AtomSep.fs_fds_setFd_self, Option.some.injEq] at hfd'
            subst hfd'
            cases hk'
            cases efd.semaphore with
            | false => simp
            | true =>
              intro heq
              have hsub : efd.count - 1#64 = 0xffffffffffffffff#64 := by simpa using heq
              have hzero : efd.count = 0#64 := by bv_omega
              exact absurd (by simp [hzero]) ‹¬ (efd.count == 0#64) = true›
          · exact hkeep _ rfl hfd'

/-- Userspace `eventfd` `write` always preserves `count ≠ ULLONG_MAX`. -/
theorem execEventfdWrite_count_ne_max {abi : AsmCore.SyscallAbi} {bufPtr count fd : BitVec 64}
    {desc : FdEntry} {efd : EventfdDesc} {mem : Memory} {os : LinuxOsState}
    (hdesc : os.fs.fds fd = some desc)
    (hkind : desc.kind = FdKind.eventfd efd)
    (hmax : efd.count ≠ 0xffffffffffffffff#64) :
    ∀ e' efd',
      (AsmCore.execEventfdWrite abi bufPtr count fd desc efd mem os).os.fs.fds fd = some e' →
      e'.kind = FdKind.eventfd efd' →
      efd'.count ≠ 0xffffffffffffffff#64 := by
  intro e' efd' hfd' hk'
  have hkeep : ∀ r : AsmCore.SyscallResult, r.os = os → r.os.fs.fds fd = some e' →
      efd'.count ≠ 0xffffffffffffffff#64 := by
    intro r hos hr; rw [hos, hdesc] at hr; cases hr; rw [hkind] at hk'; cases hk'; exact hmax
  unfold AsmCore.execEventfdWrite at hfd'
  dsimp only at hfd'
  split at hfd'
  · exact hkeep _ rfl hfd'
  · split at hfd'
    · exact hkeep _ rfl hfd'
    · split at hfd'
      · exact hkeep _ rfl hfd'
      · split at hfd'
        · exact hkeep _ rfl hfd'
        · split at hfd'
          · exact hkeep _ rfl hfd'
          · split at hfd'
            · exact hkeep _ rfl hfd'
            · split at hfd'
              · rename_i hlt
                simp only [AsmCore.SyscallResult.retVal, LinuxOsState.setFs,
                  AtomSep.fs_fds_setFd_self, Option.some.injEq] at hfd'
                subst hfd'
                cases hk'
                have hlt' : (mem.read64 bufPtr).toNat < 18446744073709551615 - efd.count.toNat := by
                  simpa using hlt
                intro heq
                have hsum := congrArg BitVec.toNat heq
                rw [BitVec.toNat_add] at hsum
                have hval : (0xffffffffffffffff#64).toNat = 18446744073709551615 := rfl
                omega
              · split at hfd'
                · exact hkeep _ rfl hfd'
                · exact hkeep _ rfl hfd'

/-- For a single `eventfd` registered with `EPOLLIN` (normalized to
    `EPOLLIN ||| EPOLLERR ||| EPOLLHUP`) and user cookie `data = d`, whenever `desc.count ≠
    ULLONG_MAX`, every event batch admitted by `ValidEpollBatch` is either empty or the singleton
    `[{ events := EPOLLIN, data := d }]`. -/
theorem validEpollBatch_singleton_eventfd_epollin {fs : FsState} {efd d : BitVec 64}
    {efdEntry : FdEntry} {desc : EventfdDesc} {outEvents : List EpollEvent}
    (hfd : fs.fds efd = some efdEntry)
    (hkind : efdEntry.kind = FdKind.eventfd desc)
    (hcnt : desc.count ≠ 0xffffffffffffffff#64)
    (hb : ValidEpollBatch fs
      { interest := [(efd, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := d })] }
      outEvents) :
    outEvents = [] ∨ outEvents = [{ events := EPOLLIN, data := d }] := by
  rcases hb with ⟨chosen, hnodup, hmem, hpairs⟩
  cases chosen with
  | nil =>
    cases outEvents with
    | nil => exact Or.inl rfl
    | cons _ _ => cases hpairs
  | cons p ps =>
    have hp := hmem p (List.Mem.head _)
    simp only [List.mem_singleton] at hp
    subst hp
    cases ps with
    | cons q qs =>
      have hq := hmem q (List.Mem.tail _ (List.Mem.head _))
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, true_or, not_true_eq_false,
        false_and] at hnodup
    | nil =>
      cases outEvents with
      | nil => cases hpairs
      | cons ev rest =>
        cases rest with
        | cons _ _ => exact absurd hpairs.2 (by simp [ValidEpollPairs])
        | nil =>
          right
          rcases hpairs with ⟨hev, _⟩
          unfold ValidEpollEntryEvent at hev
          rcases hev with ⟨hdata, hne, hmask⟩
          simp only [hfd, hkind, beq_eq_false_iff_ne.mpr hcnt, Bool.false_eq_true,
            ↓reduceIte] at hmask
          have hallow :
              ((EPOLLIN ||| EPOLLERR ||| EPOLLHUP) &&& (EPOLLIN ||| EPOLLOUT ||| 0#32)) = EPOLLIN := by
            decide +kernel
          rw [hallow] at hmask
          have h1lsb : ∀ k : Nat, (EPOLLIN).getLsbD (k + 1) = false := by
            intro k
            simp [EPOLLIN, BitVec.getLsbD_ofNat, Nat.testBit_succ]
          have hhi : ∀ k : Nat, k + 1 < 32 → ev.events.getLsbD (k + 1) = false := by
            intro k hlt
            have hb := congrArg (fun x : BitVec 32 => x.getLsbD (k + 1)) hmask
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
              h1lsb k, hlt, decide_true, Bool.not_false, Bool.and_true] at hb
            exact hb
          have h0 : ev.events.getLsbD 0 = true := by
            cases h0 : ev.events.getLsbD 0 with
            | true => rfl
            | false =>
              exfalso; apply hne
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              cases i with
              | zero => simpa using h0
              | succ k => simpa using hhi k hi
          have hev_eq : ev.events = EPOLLIN := by
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            cases i with
            | zero => simpa [EPOLLIN] using h0
            | succ k => rw [hhi k hi, h1lsb k]
          cases ev; simp_all

/-! ## 3. Thread-Independent FD / Stdin Ownership & Generic Non-Special `SVC #0` Lifting -/

/-- Thread-independent shared file-descriptor ownership in `MtWpUnified`. -/
abbrev mtFdOwn {Extra : Nat → Iris.GFunctor} (fd : BitVec 64) (dq : DFrac)
    (entry : FdEntry) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragFdOwn fd dq entry))

/-- Thread-independent dynamic file-descriptor slot credit (`k` free slots in `[3, 1024)`). -/
abbrev mtFdCredit {Extra : Nat → Iris.GFunctor} (k : Nat) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragFdCredit k))

/-- Thread-independent batch `stdin` ownership (ensuring `stdioClosed = 0` so `allocFdFrom 0`
    allocates from `[3, 1024)`). -/
abbrev mtStdin {Extra : Nat → Iris.GFunctor} (rem : List (BitVec 8)) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragStdin rem))

/-- Split or combine dynamic FD slot credits. -/
theorem mtFdCredit_add {Extra : Nat → Iris.GFunctor} (m n : Nat) :
    mtFdCredit (Extra := Extra) (m + n) ⊣⊢ iprop(mtFdCredit m ∗ mtFdCredit n) := by
  simp only [mtFdCredit, AtomSep.fragFdCredit_add, atTid_op, ownMtFrag_op]
  exact .rfl

/-- Split or combine fractional FD ownership. -/
theorem mtFdOwn_op_dfrac {Extra : Nat → Iris.GFunctor} (fd : BitVec 64) (dq1 dq2 : DFrac)
    (entry : FdEntry) :
    mtFdOwn (Extra := Extra) fd (dq1 • dq2) entry ⊣⊢
      iprop(mtFdOwn fd dq1 entry ∗ mtFdOwn fd dq2 entry) := by
  simp only [mtFdOwn, AtomSep.fragFdOwn_op_dfrac, atTid_op, ownMtFrag_op]
  exact .rfl

private theorem upred_eq_of_equiv {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q; congr; funext n x
  exact propext ⟨h.1 n x, h.2 n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (α := MtIPropFor Extra) BIBase.sep where
  assoc _ _ _ := upred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (α := MtIPropFor Extra) BIBase.sep where
  comm _ _ := upred_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q :=
  h ▸ .rfl

private theorem pure_have {Extra : Nat → Iris.GFunctor} {P A R Q : MtIPropFor Extra} {φ : Prop}
    (hsplit : P ⊢ iprop(A ∗ R)) (hp : A ⊢ ⌜φ⌝) (h : φ → P ⊢ Q) : P ⊢ Q :=
  pure_elim _ (hsplit.trans (sep_elim_left.trans hp)) h

private theorem bupd_step_traceChan {Extra : Nat → Iris.GFunctor}
    {P R Q : MtIPropFor Extra} (tr delta : List Arm64.Effect) (rem : Nat)
    (hsplit : P ⊢ iprop((ownTraceChanAuth tr rem ∗ erasedTrace) ∗ R))
    (hcont : ∀ rem' : Nat,
      iprop(ownTraceChanAuth (tr ++ delta) rem' ∗ erasedTrace ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  bupd_step (traceChan_erased_bupd (Extra := Extra) tr delta rem) hsplit
    ((entails_of_eq (Q := iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') ∗
      (erasedTrace ∗ R))) (by ac_rfl)).trans
      (sep_exists_right.mp.trans (exists_elim fun rem' =>
        (entails_of_eq (by ac_rfl)).trans (hcont rem'))))

private theorem wpOneStepModeStop_tot_intro_running_rem {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pre : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect) (rem : Nat),
      MtStateWfU ms → ms.shared.groupExit = none → ms.lthreads tid = some (os, ts) →
      ts.status = .Running → ts.pc = pc → ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ownTraceChanAuth tr rem ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗
              ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗
                |==> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  Post (threadNextU ms' tid) ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then threadContU .tot childWp ms' ms.nextTid ⊤
                   else iprop(emp))))) :
    Pre ⊢ wpOneStepModeStop .tot prog stop childWp tid E pc Post := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  refine (entails_of_eq (Q := iprop((∃ rem : Nat, ownTraceChanAuth tr rem) ∗
    (Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
     blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))) (by ac_rfl)).trans
    (sep_exists_right.mp.trans (exists_elim fun rem =>
      (entails_of_eq (by ac_rfl)).trans (hstep ms os ts tr rem hwf hge hl hrun hpc haw)))

private theorem readReg64_of_regs_eq {ms : GhostMtState} {ts : ThreadState} {rb : MachineRegs}
    (hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb) (r : Reg) :
    (ms.toThreadSingle ts).readReg64 r = rb.readReg64 r := by
  rw [← MachineRegs.readReg64_ofState, hrb]

private theorem exclMonPreserved_applyThreadSingle_inv {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} :
    ExclMonPreservedOrCleared ms (ms.applyThreadSingle tid ts s' none true) := by
  intro t ts' ht'
  by_cases h : t = tid
  · subst h
    rw [GhostMtState.threads_applyThreadSingle_self] at ht'
    exact Or.inl (by cases ht'; rfl)
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ h] at ht'
    simp only [↓reduceIte, Option.map_eq_some_iff] at ht'
    obtain ⟨ts0, hts0, rfl⟩ := ht'
    simp only [ThreadState.invalidateExclMonIfChanged]
    cases hmon : ts0.exclMon with
    | none => exact Or.inl rfl
    | some _ =>
      dsimp only
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨ts0, hts0, by rw [hmon]⟩

private theorem linuxMemRel_upd_dyn_fd {cfg : AtomSep.VaSlotConfig} {m : Memory}
    {os : LinuxOsState} {fd : BitVec 64} {desc desc' : FdEntry} {frame : LinuxMemFrag}
    (hne1 : fd ≠ 1#64) (hne2 : fd ≠ 2#64) (hns : desc.kind ≠ .stdio)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd fd (some desc')))
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame) := by
  have hinv : AtomSep.FsOfdInv os.fs := AtomSep.linuxMemRel_fsOfdInv_of_fdOwn (linuxMemRel_mono_left hrel)
  obtain ⟨hne0, _, hsfd⟩ := linuxMemRel_fd_eq_of_ne_stdio hns (linuxMemRel_mono_left hrel)
  have hlt := linuxMemRel_fd_lt_maxOpenFds (linuxMemRel_mono_left hrel)
  have hfrNone : frame.os.fds fd = none := by
    cases hff : frame.os.fds fd with
    | none => rfl
    | some p2 =>
      have hfrag : (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds fd =
          some (.own 1, Iris.toAgree ⟨desc⟩) := by
        simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0]
      obtain ⟨_, hdq_op, _⟩ := hrel.2.2.2.2.2.1.2 fd _ (by
        change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds fd • frame.os.fds fd = _
        rw [hfrag, hff]; rfl)
      exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p2.1 hdq_op.validN)
  have hinv' : AtomSep.FsOfdInv (os.fs.setFd fd (some desc')) :=
    AtomSep.fsOfdInv_setFd_existing hinv hsfd desc' (fun h => absurd h.1 hns)
  have hne_eq : ∀ k, k ≠ fd → (os.fs.setFd fd (some desc')).fds k = os.fs.fds k := fun k hk =>
    AtomSep.fs_fds_setFd_ne_of_unaliased hinv hk desc'
      (Or.inr (Or.inl ⟨desc, hsfd, fun h => hns h.1⟩))
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  have hcnt : AtomSep.freeDynamicFds (os.fs.setFd fd (some desc')) = AtomSep.freeDynamicFds os.fs := by
    unfold AtomSep.freeDynamicFds
    refine List.countP_congr fun i _ => ?_
    by_cases hi : BitVec.ofNat 64 (i + 3) = fd
    · rw [hi, AtomSep.fs_fds_setFd_self, hsfd]; rfl
    · rw [hne_eq _ hi]
  have hfds0 : (os.fs.setFd fd (some desc')).fds 0#64 = os.fs.fds 0#64 := hne_eq 0#64 hne0.symm
  have hfds1 : (os.fs.setFd fd (some desc')).fds 1#64 = os.fs.fds 1#64 := hne_eq 1#64 hne1.symm
  have hfds2 : (os.fs.setFd fd (some desc')).fds 2#64 = os.fs.fds 2#64 := hne_eq 2#64 hne2.symm
  have hsc : (os.fs.setFd fd (some desc')).stdioClosed = os.fs.stdioClosed :=
    AtomSep.fs_setFd_stdioClosed ..
  have hisc : ∀ k, (os.fs.setFd fd (some desc')).isStdioClosed k = os.fs.isStdioClosed k :=
    fun k => AtomSep.fs_setFd_isStdioClosed os.fs fd k _
  have hfs' : AtomSep.DfracAgreePredOptRel (AtomSep.FsViewRel (os.setFs (os.fs.setFd fd (some desc'))))
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.fsEntries := by
    have hfeEq : (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.fsEntries =
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.fsEntries := rfl
    rw [hfeEq]
    cases hfe : (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.fsEntries with
    | none => trivial
    | some p =>
      rw [hfe] at hfs
      obtain ⟨hdq, v, hag, hrelV⟩ := hfs
      refine ⟨hdq, v, hag, ?_⟩
      cases v with
      | plain entries =>
        unfold AtomSep.FsViewRel at hrelV ⊢
        dsimp only at hrelV ⊢
        exact ⟨by
            funext path
            unfold FsState.entries
            dsimp only [LinuxOsState.setFs]
            rw [show (os.fs.setFd fd (some desc')).kernel.tree = os.fs.kernel.tree from
              AtomSep.fs_setFd_tree ..]
            exact congrFun hrelV.1 path,
          (AtomSep.fs_setFd_cwd ..).trans hrelV.2.1,
          (AtomSep.fs_setFd_umask ..).trans hrelV.2.2⟩
      | tree t =>
        unfold AtomSep.FsViewRel at hrelV ⊢
        dsimp only at hrelV ⊢
        exact ⟨(AtomSep.fs_setFd_tree ..).trans hrelV.1,
          (AtomSep.fs_setFd_cwd ..).trans hrelV.2.1,
          (AtomSep.fs_setFd_umask ..).trans hrelV.2.2⟩
  refine ⟨hd, hc, ha, hbrk, hphys, ⟨fun _ => hinv', ?_⟩,
    by show (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.fdCredit.val ≤
          AtomSep.freeDynamicFds (os.fs.setFd fd (some desc'))
       rw [hcnt]; exact hfdc,
    ?_, ?_, ?_, hfs', hva, hsa, hsas, hsm, hsp⟩
  · intro k x hk_x
    by_cases hk : k = fd
    · subst hk
      change (LinuxMemFrag.fragFdOwn k (.own 1) desc').os.fds k • frame.os.fds k = some x at hk_x
      rw [show (LinuxMemFrag.fragFdOwn k (.own 1) desc').os.fds k =
          some (.own 1, Iris.toAgree ⟨desc'⟩) by
            simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0], hfrNone] at hk_x
      injection hk_x with hx; subst hx
      exact ⟨⟨hne0, hlt⟩, Iris.DFrac.valid_own_one, desc', rfl,
        AtomSep.fdsEntryRel_of_eq (AtomSep.fs_fds_setFd_self ..)⟩
    · obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds.2 k x (by
        change (LinuxMemFrag.fragFdOwn fd (.own 1) desc').os.fds k • frame.os.fds k = some x at hk_x
        change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k • frame.os.fds k = some x
        simp [LinuxMemFrag.fragFdOwn, hne0, hk] at hk_x ⊢; exact hk_x)
      exact ⟨hne0_k, hdq_x, e0, hag_x, AtomSep.fdsEntryRel_congr (hne_eq k hk) hs0⟩
  · -- stdin
    have hstEq : (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.stdin =
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stdin := rfl
    have hsoEq : (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.stdout =
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stdout := rfl
    rw [hstEq, hsoEq]
    cases hst : (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stdin with
    | none => trivial
    | some e =>
      rw [hst] at hsi
      cases e with
      | invalid => exact False.elim hsi
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch rem =>
          unfold AtomSep.ExclOptRel AtomSep.StdinViewRel at hsi ⊢
          simp only [LinuxOsState.setFs, hfds0, hsc,
            AtomSep.fs_setFd_stdin, AtomSep.fs_setFd_stdinQueue, AtomSep.fs_setFd_stdinPos]
          exact hsi
        | interactive pos avail queue kIn kOut kErr closed allBytes =>
          unfold AtomSep.ExclOptRel AtomSep.StdinViewRel at hsi ⊢
          simp only [LinuxOsState.setFs, hfds0, hfds1, hfds2, hsc, hisc,
            AtomSep.fs_setFd_stdin, AtomSep.fs_setFd_stdinQueue, AtomSep.fs_setFd_stdinPos,
            AtomSep.fs_setFd_stdinKind, AtomSep.fs_setFd_stdoutKind, AtomSep.fs_setFd_stderrKind,
            AtomSep.fs_setFd_allStdin]
          exact hsi
  · -- stdout
    have hsoEq : (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.stdout =
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stdout := rfl
    have hseEq : (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.stderr =
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stderr := rfl
    rw [hsoEq, hseEq]
    cases hst : (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stdout with
    | none => trivial
    | some e =>
      rw [hst] at hso
      cases e with
      | invalid => exact False.elim hso
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs =>
          simpa [AtomSep.ExclOptRel, AtomSep.StdoutViewRel, LinuxOsState.setFs,
            hfds1, hisc] using hso
        | channel evs =>
          simpa [AtomSep.ExclOptRel, AtomSep.StdoutViewRel, LinuxOsState.setFs] using hso
  · -- stderr
    have hseEq : (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.stderr =
        (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stderr := rfl
    rw [hseEq]
    cases hst : (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame).os.stderr with
    | none => trivial
    | some e =>
      rw [hst] at hse
      cases e with
      | invalid => exact False.elim hse
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs =>
          simpa [AtomSep.ExclOptRel, AtomSep.StderrViewRel, LinuxOsState.setFs,
            hfds2, hisc] using hse
        | inChannel => trivial

private theorem mtStateAuth_update_regs_linux_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {rb rb' : MachineRegs} {fPre fPost : LinuxMemFrag}
    (hts : ms.threads tid = some ts)
    (hva' : UserVaMapped s'.mem)
    (hsig' : MtSigStateInv (ms.applyThreadSingle tid ts s' none true))
    (hshPre : SharedLinuxOnly fPre) (hshPost : SharedLinuxOnly fPost)
    (hcodePre : fPre.codeMem = fun _ => none) (hcodePost : fPost.codeMem = fun _ => none)
    (hrb' : MachineRegs.ofState s' = rb')
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hfpcr : s'.fpcr = ts.fpcr)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank)
    (hfrozen : AtomSep.KeepsFrozen ms.shared.mem s'.mem)
    (hlin : ∀ frame : LinuxMemFrag,
      UserVaMapped ms.shared.mem →
      LinuxMemRel AtomSep.arm64VaSlotConfig ms.shared.mem (ms.toThreadSingle ts).os (fPre • frame) →
      LinuxMemRel AtomSep.arm64VaSlotConfig s'.mem s'.os (fPost • frame))
    (hmov : s'.sve.pendingMovprfx = none)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre))) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗
                 regsOwnAt tid rb' ∗
                 ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) := by
  simp only [regsOwnAt_eq]
  rw [atTid_ofLinux_shared mainTid tid fPre hshPre, atTid_ofLinux_shared mainTid tid fPost hshPost]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; exact hva')
    (hsig' := hsig')
    (hrel := fun ff hva _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h hmov)
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap (ms := ms)
        (ms' := ms.applyThreadSingle tid ts s' none true)
        (f := atTid tid (fragRegs rb • AtomSep.ofLinux fPre))
        (f' := atTid tid (fragRegs rb' • AtomSep.ofLinux fPost))
        (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
        (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
        rfl rfl hzva hcache (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw (hcpu := hcpu))
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    have hcpu := (AtomSep.machineRelProp_iff_linux _ _).mp hs
    have hlin_pre : LinuxMemRel AtomSep.arm64VaSlotConfig ms.shared.mem (ms.toThreadSingle ts).os
        (fPre • AtomSep.toLinux (projectTid tid ff)) := by
      have h1 := hcpu.2.2.2.2
      have hunit : ({} : LinuxMemFrag) • fPre = fPre := Iris.ORA.unit_left_id_L
      rw [AtomSep.toLinux_op, AtomSep.toLinux_op, AtomSep.toLinux_fragRegs,
        AtomSep.toLinux_ofLinux, hunit] at h1
      exact h1
    have hlin_post := hlin (AtomSep.toLinux (projectTid tid ff)) hva hlin_pre
    refine (AtomSep.machineRelProp_iff_linux s' _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- regs
      have hreg_pre := hcpu.1
      have hfrNone : (projectTid tid ff).regs = none := by
        cases hfr : (projectTid tid ff).regs with
        | none => rfl
        | some e =>
          change AtomSep.ExclOptRel _ (((fragRegs rb).regs • (AtomSep.ofLinux fPre).regs) • (projectTid tid ff).regs) at hreg_pre
          rw [hfr] at hreg_pre
          simp only [fragRegs, AtomSep.fragRegsCore, AtomSep.ofLinux, AtomSep.ofLinuxCore] at hreg_pre
          exact False.elim hreg_pre
      change AtomSep.ExclOptRel _ (((fragRegs rb').regs • (AtomSep.ofLinux fPost).regs) • (projectTid tid ff).regs)
      rw [hfrNone]
      simp only [fragRegs, AtomSep.fragRegsCore, AtomSep.ofLinux, AtomSep.ofLinuxCore,
        AtomSep.ExclOptRel]
      exact hrb'
    · -- tpidr
      have htp_pre := hcpu.2.1
      have htp_eq : ((fragRegs rb' • AtomSep.ofLinux fPost) • projectTid tid ff).tpidr =
          ((fragRegs rb • AtomSep.ofLinux fPre) • projectTid tid ff).tpidr := rfl
      rw [htp_eq]; simpa [MtState.toThreadSingle, htpidr] using htp_pre
    · -- exclBound
      intro k hk
      have heb_eq : ((fragRegs rb' • AtomSep.ofLinux fPost) • projectTid tid ff).exclBound =
          ((fragRegs rb • AtomSep.ofLinux fPre) • projectTid tid ff).exclBound := rfl
      rw [heb_eq] at hk
      exact Nat.le_trans hexcl (hcpu.2.2.1 k hk)
    · -- icache
      rcases hcpu.2.2.2.1 with ⟨hic_code, hic_rx⟩
      refine ⟨fun a ag hag => ?_, fun a r hr => ?_⟩
      · have hc_eq : ((fragRegs rb' • AtomSep.ofLinux fPost) • projectTid tid ff).codeMem a =
            ((fragRegs rb • AtomSep.ofLinux fPre) • projectTid tid ff).codeMem a := by
          change (((fragRegs rb').codeMem a • (AtomSep.ofLinux fPost).codeMem a) • (projectTid tid ff).codeMem a) =
            (((fragRegs rb).codeMem a • (AtomSep.ofLinux fPre).codeMem a) • (projectTid tid ff).codeMem a)
          simp [fragRegs, AtomSep.fragRegsCore, AtomSep.ofLinux, AtomSep.ofLinuxCore, hcodePre, hcodePost]
        rw [hc_eq] at hag
        exact Nat.le_trans (hic_code a ag hag) (hicache a)
      · have hr_eq : ((fragRegs rb' • AtomSep.ofLinux fPost) • projectTid tid ff).rxStage a =
            ((fragRegs rb • AtomSep.ofLinux fPre) • projectTid tid ff).rxStage a := rfl
        rw [hr_eq] at hr
        obtain ⟨b, hrag, hperm, hnlf, hread, hrank⟩ := hic_rx a r hr
        have hcells : s'.mem.cells a = ms.shared.mem.cells a := by
          apply hfrozen a
          change (ms.shared.mem.perm a).frozen = true
          dsimp only [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle] at hperm
          rw [hperm]; rfl
        exact ⟨b, hrag,
          by change s'.mem.perm a = some Perm.rx; simp only [Mem.perm, hcells]; exact hperm,
          by change s'.mem.isLazyFree a = false; simp only [Mem.isLazyFree, hcells]; exact hnlf,
          by change s'.mem.read8 a = b; simp only [Mem.read8, hcells]; exact hread,
          Nat.le_trans hrank (hicache a)⟩
    · have hunit : ({} : LinuxMemFrag) • fPost = fPost := Iris.ORA.unit_left_id_L
      rw [AtomSep.toLinux_op, AtomSep.toLinux_op, AtomSep.toLinux_fragRegs,
        AtomSep.toLinux_ofLinux, hunit]
      exact hlin_post
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore,
      AtomSep.ofLinux, AtomSep.ofLinuxCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw
    exact hhw

private theorem mtSigStateInv_of_sigs_eq {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State}
    (hts : ms.threads tid = some ts)
    (hsig : MtSigStateInv ms)
    (hrlim : s'.os.rlimits = ms.shared.rlimits)
    (hsm : s'.os.sigMask = ts.sigMask)
    (hsp : s'.os.sigPending = ts.sigPending) :
    MtSigStateInv (ms.applyThreadSingle tid ts s' none true) := by
  rcases hsig with ⟨hshared, hth⟩
  refine ⟨?_, ?_⟩
  · change s'.os.rlimits = {}; rw [hrlim]; exact hshared
  · intro t ts' ht'
    by_cases h : t = tid
    · subst h
      rw [GhostMtState.threads_applyThreadSingle_self] at ht'
      cases ht'
      have hts_sig := hth t ts hts
      simpa [hsm, hsp] using hts_sig
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ h] at ht'
      simp only [↓reduceIte, Option.map_eq_some_iff] at ht'
      obtain ⟨ts0, hts0, rfl⟩ := ht'
      have hts0_sig := hth t ts0 hts0
      simpa [ThreadState.invalidateExclMonIfChanged] using hts0_sig

private theorem wrapSvcState_eq_of_retVal {s : Arm64.State} {mem' : Memory}
    {os' : LinuxOsState} {ret : BitVec 64}
    (hfrozen : AtomSep.KeepsFrozen s.mem mem') :
    Arm64.wrapSvcState s (Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret)) =
      { Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret) with exclMon := none } := by
  apply CpuState.ext <;> try rfl
  · apply Mem.ext; funext a
    simp only [Arm64.wrapSvcState, AsmCore.SyscallResult.retVal]
    split
    · next hf => exact (hfrozen a hf).symm
    · rfl
  · funext a
    simp only [Arm64.wrapSvcState, AsmCore.SyscallResult.retVal]
    split
    · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2.symm
    · rfl

private theorem evalSvcRel_retVal_props {s sRaw s' : Arm64.State} {mem' : Memory}
    {os' : LinuxOsState} {ret : BitVec 64}
    (hrun : s.status = .Running)
    (hraw : sRaw = Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret))
    (hfrozen : AtomSep.KeepsFrozen s.mem mem')
    (heval : evalSvcRel Arm64.Syscall.standard s s')
    (hstd : ∀ sr, Arm64.Syscall.standard s sr → sr = sRaw) :
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧
    MachineRegs.ofState s' = { MachineRegs.ofState s with x0 := ret } ∧
    s'.mem = mem' ∧ s'.os = os' ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧ s'.fpcr = s.fpcr ∧
    s'.exclFails = s.exclFails ∧ s'.icache = s.icache ∧
    s'.sve.pendingMovprfx = none ∧ s'.zvaGranule = s.zvaGranule ∧ s'.cacheLine = s.cacheLine ∧
    s'.cpu = s.cpu := by
  rcases heval with ⟨sr, sve', hsr, _, hmov', rfl⟩
  have heq := hstd sr hsr
  subst heq; subst hraw
  rw [wrapSvcState_eq_of_retVal hfrozen]
  have hregs : MachineRegs.ofState
      { Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret) with exclMon := none, sve := sve' } =
      { MachineRegs.ofState s with x0 := ret } := by
    have hw := MachineRegs.ofState_writeReg64 s Reg.x0 ret
    exact hw
  exact ⟨hrun, rfl, hregs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmov', rfl, rfl, rfl⟩

private theorem sharedLinuxOnly_op {a b : LinuxMemFrag}
    (ha : SharedLinuxOnly a) (hb : SharedLinuxOnly b) : SharedLinuxOnly (a • b) := by
  rcases ha with ⟨ha1, ha2, ha3⟩
  rcases hb with ⟨hb1, hb2, hb3⟩
  exact ⟨by change a.os.sigAltStack • b.os.sigAltStack = none; rw [ha1, hb1]; rfl,
    by change a.os.sigMask • b.os.sigMask = none; rw [ha2, hb2]; rfl,
    by change a.os.sigPending • b.os.sigPending = none; rw [ha3, hb3]; rfl⟩

private theorem codeMem_op_none {a b : LinuxMemFrag}
    (ha : a.codeMem = fun _ => none) (hb : b.codeMem = fun _ => none) :
    (a • b).codeMem = fun _ => none := by
  funext addr
  change a.codeMem addr • b.codeMem addr = none
  rw [ha, hb]; rfl

private theorem ownMtStateAuth_linux_agree {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {f : LinuxMemFrag}
    (hts : ms.threads tid = some ts) (hsh : SharedLinuxOnly f) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux f))) ⊢
      ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
       LinuxMemRel AtomSep.arm64VaSlotConfig ms.shared.mem (ms.toThreadSingle ts).os f⌝ := by
  rw [atTid_ofLinux_shared mainTid tid f hsh]
  refine (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun ⟨hva, hsig, hmr⟩ => ?_)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  have hcpu := (AtomSep.machineRelProp_iff_linux _ _).mp hts_mr.2.1
  rw [projectTid_atTid, AtomSep.toLinux_ofLinux] at hcpu
  exact ⟨hva, hsig, hcpu.2.2.2.2⟩

/-- Generic `wpOneStepModeStop .tot Program.pureMem` helper for deterministic, memory-preserving,
    non-special Linux syscalls (`eventfd2`, `epoll_create1`, `epoll_ctl`, `eventfd` `write`).
    Requires zero `exclMonAt`. -/
private theorem wpOneStep_pureMem_det_linux_ro {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc nr : BitVec 64} {rb : MachineRegs}
    {fPre : LinuxMemFrag}
    {Post : BitVec 64 → LinuxMemFrag → Prop}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hns : isMtSpecialSyscall nr = false)
    (hnot_rtsig : nr ≠ SYS_RT_SIGACTION)
    (hshPre : SharedLinuxOnly fPre)
    (hcodePre : fPre.codeMem = fun _ => none)
    (hsem : ∀ (s : Arm64.State),
      s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      LinuxMemRel AtomSep.arm64VaSlotConfig s.mem s.os fPre →
      ∃ ret os' fPost,
        SharedLinuxOnly fPost ∧ fPost.codeMem = (fun _ => none) ∧
        Post ret fPost ∧
        os'.rlimits = s.os.rlimits ∧
        os'.sigMask = s.os.sigMask ∧ os'.sigPending = s.os.sigPending ∧
        (∀ sRaw, Arm64.Syscall.standard s sRaw ↔
          sRaw = Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal s.mem os' ret)) ∧
        (∀ frame,
          LinuxMemRel AtomSep.arm64VaSlotConfig s.mem s.os (fPre • frame) →
          LinuxMemRel AtomSep.arm64VaSlotConfig s.mem os' (fPost • frame)))
    (hnot_mask : nr ≠ SYS_RT_SIGPROCMASK := by decide) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre))) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ ret fPost, ⌜Post ret fPost⌝ ∗
            regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost)))) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := Program.pureMem) hts hpc halign
      decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre))))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_linux_agree (Extra := Extra) hts hshPre)
    fun ⟨hva, hsig, hlinPre⟩ => ?_
  let s := ms.toThreadSingle ts
  have hx8 : s.readReg64 Reg.x8 = nr := (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  obtain ⟨ret, os', fPost, hshPost, hcodePost, hpost, hrlim, hsm, hsp, hstd, hupd⟩ :=
    hsem s hrun hpc hrb hva hlinPre
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ s', evalSvcRel Arm64.Syscall.standard (ms.toThreadSingle ts) s' ∧
        ms'_raw = ms.ms.applyThreadSingle os ts s' none true := fun ms'_raw =>
    mtSvcStep_pureMem_of_nonSpecial (ms := ms.ms) (ms' := ms'_raw) (tid := os) (ts := ts)
      (hx8 ▸ hns) (hx8 ▸ hnot_rtsig) (hx8 ▸ hnot_mask) (mtStateWfU_monoNs hwf)
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hex : ∃ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw := by
    let sRaw := Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal s.mem os' ret)
    refine ⟨ms.ms.applyThreadSingle os ts { Arm64.wrapSvcState s sRaw with sve := ts.sve } none true,
      MtStep.exec_svc hge hos_ms hrun haw hfetch hmov ((hsvc_iff _).mpr ?_)⟩
    exact ⟨{ Arm64.wrapSvcState s sRaw with sve := ts.sve },
      ⟨sRaw, ts.sve, (hstd sRaw).mpr rfl, rfl, hmov, rfl⟩, rfl⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨s', heval, rfl⟩ := (hsvc_iff ms'_raw).mp (mtStep_svc_inv hos_ms haw hfetch hmt hmov
    (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  obtain ⟨hrun', hpc', hrb', hmem', hos', htp', hdit', hfpcr', hexcl', hic', hmov', hzva', hcache', hcpu'⟩ :=
    evalSvcRel_retVal_props hrun rfl (fun _ _ => rfl) heval (fun sr hsr => (hstd sr).mp hsr)
  let ms' : GhostMtState := ms.applyThreadSingle tid ts s' none true
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' none true :=
    ms_applyThreadSingle_of_lthreads hl
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' none true
  have hsig' : MtSigStateInv ms' :=
    mtSigStateInv_of_sigs_eq hts hsig
      (hos' ▸ hrlim) (hos' ▸ hsm) (hos' ▸ hsp)
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc', show s.pc = pc from hpc]
  refine bupd_step (mtStateAuth_update_regs_linux_apply (Extra := Extra) hts
      (hmem' ▸ hva) hsig' hshPre hshPost hcodePre hcodePost (by rw [hrb', hrb])
      htp' hdit' hfpcr' (by rw [hexcl']; exact Nat.le_refl _) (fun a => by rw [hic']; exact Nat.le_refl _)
      (fun _ _ => by rw [hmem']; rfl)
      (fun frame _ hmr => hmem' ▸ hos' ▸ hupd frame hmr)
      hmov' hzva' hcache' (hcpu := hcpu'))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms)
      (ms' := ms')
      (by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem']; rfl)
      (Nat.le_refl _)
      (exclMonPreserved_applyThreadSingle_inv))
    (R := iprop(ownMtStateAuth ms' ∗
      regsOwnAt tid { rb with x0 := ret } ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost)) ∗
      codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step_traceChan tr (mtStepEffects Program.pureMem ms.ms os
      (ms.ms.applyThreadSingle os ts s' none true)) rem
    (R := iprop(ownExclMonAuth ms' ∗
      ownMtStateAuth ms' ∗
      regsOwnAt tid { rb with x0 := ret } ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost)) ∗
      codeWord pc svc0WordU ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms_eq, hstep_rel⟩ ?_
  have hnext : ¬ (ms'.nextTid > ms.nextTid) := Nat.lt_irrefl _
  simp only [htn, hnext, ↓reduceIte]
  refine (entails_of_eq (Q := iprop(
    (ownMtStateAuth ms' ∗
     ownSpawnAuth (mtIsMultiThreaded ms) ∗
     ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os
       (ms.ms.applyThreadSingle os ts s' none true)) rem' ∗
     blockedRegsPoolU ms (ms.nextTid - 1) ∗
     ownExclMonAuth ms') ∗
    (regsOwnAt tid { rb with x0 := ret } ∗
     ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) ∗
    (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans ?_
  refine sep_mono (mtStateInterpStop_applyThreadSingle_running hwf hge hts hrun haw hrun') ?_
  refine (sep_elim_left.trans ?_)
  have hex1 :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) ⊢
      iprop(∃ fPost0 : LinuxMemFrag, ⌜Post ret fPost0⌝ ∗
            regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0))) :=
    exists_intro_trans fPost (mtU_sep_pure_intro_l hpost .rfl)
  have hex2 :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) ⊢
      iprop(∃ ret0 fPost0, ⌜Post ret0 fPost0⌝ ∗
            regsOwnAt tid { rb with x0 := ret0 } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0))) :=
    exists_intro_trans ret hex1
  refine (sep_emp.mpr.trans (sep_mono ?_ ?_))
  · exact mtU_sep_pure_intro_l trivial hex2
  · exact (sep_emp.mpr.trans (sep_mono wokenRegsPoolU_applyThreadSingle .rfl))

/-- Generic `wpOneStepModeStop .tot Program.pureMem` helper for relational and/or memory-writing
    non-special Linux syscalls (`eventfd` `read`, `epoll_pwait`). Takes `exclMonAt tid r` and
    clears it to `exclMonAt tid none`. -/
private theorem wpOneStep_pureMem_rel_linux_rw {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc nr : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {fPre : LinuxMemFrag}
    {Post : BitVec 64 → LinuxMemFrag → Prop}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hns : isMtSpecialSyscall nr = false)
    (hnot_rtsig : nr ≠ SYS_RT_SIGACTION)
    (hshPre : SharedLinuxOnly fPre)
    (hcodePre : fPre.codeMem = fun _ => none)
    (hsem : ∀ (s : Arm64.State),
      s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      LinuxMemRel AtomSep.arm64VaSlotConfig s.mem s.os fPre →
      ∀ sRaw, Arm64.Syscall.standard s sRaw →
        ∃ ret mem' os' fPost,
          sRaw = Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret) ∧
          UserVaMapped mem' ∧
          AtomSep.KeepsFrozen s.mem mem' ∧
          SharedLinuxOnly fPost ∧ fPost.codeMem = (fun _ => none) ∧
          Post ret fPost ∧
          os'.rlimits = s.os.rlimits ∧
          os'.sigMask = s.os.sigMask ∧ os'.sigPending = s.os.sigPending ∧
          (∀ frame,
            LinuxMemRel AtomSep.arm64VaSlotConfig s.mem s.os (fPre • frame) →
            LinuxMemRel AtomSep.arm64VaSlotConfig mem' os' (fPost • frame)))
    (hnot_mask : nr ≠ SYS_RT_SIGPROCMASK := by decide) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          exclMonAt tid r ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre))) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          exclMonAt tid none ∗
          ∃ ret fPost, ⌜Post ret fPost⌝ ∗
            regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost)))) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ exclMonAt tid r ∗
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := Program.pureMem) hts hpc halign
      decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ exclMonAt tid r ∗
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre))))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclMonAt tid r ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_linux_agree (Extra := Extra) hts hshPre)
    fun ⟨hva, hsig, hlinPre⟩ => ?_
  let s := ms.toThreadSingle ts
  have hx8 : s.readReg64 Reg.x8 = nr := (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ s', evalSvcRel Arm64.Syscall.standard (ms.toThreadSingle ts) s' ∧
        ms'_raw = ms.ms.applyThreadSingle os ts s' none true := fun ms'_raw =>
    mtSvcStep_pureMem_of_nonSpecial (ms := ms.ms) (ms' := ms'_raw) (tid := os) (ts := ts)
      (hx8 ▸ hns) (hx8 ▸ hnot_rtsig) (hx8 ▸ hnot_mask) (mtStateWfU_monoNs hwf)
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclMonAt tid r ∗
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hex : ∃ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw := by
    obtain ⟨sRaw, hsRaw⟩ := AtomSep.syscall_standard_total s
    refine ⟨ms.ms.applyThreadSingle os ts { Arm64.wrapSvcState s sRaw with sve := ts.sve } none true,
      MtStep.exec_svc hge hos_ms hrun haw hfetch hmov ((hsvc_iff _).mpr ?_)⟩
    exact ⟨{ Arm64.wrapSvcState s sRaw with sve := ts.sve },
      ⟨sRaw, ts.sve, hsRaw, rfl, hmov, rfl⟩, rfl⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨s', heval, rfl⟩ := (hsvc_iff ms'_raw).mp (mtStep_svc_inv hos_ms haw hfetch hmt hmov
    (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  rcases heval with ⟨sRaw, sve', hsRaw, _, hmov', rfl⟩
  obtain ⟨ret, mem', os', fPost, hrawEq, hva', hfrozen, hshPost, hcodePost, hpost, hrlim, hsm, hsp, hupd⟩ :=
    hsem s hrun hpc hrb hva hlinPre sRaw hsRaw
  have hwrap : Arm64.wrapSvcState s sRaw = { sRaw with exclMon := none } :=
    hrawEq ▸ wrapSvcState_eq_of_retVal hfrozen
  generalize hsNextDef : ({ Arm64.wrapSvcState s sRaw with sve := sve' } : Arm64.State) = sNext
  have hsNextEq : sNext = { Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret) with exclMon := none, sve := sve' } := by
    rw [← hsNextDef, hwrap, hrawEq]
  have hrun' : sNext.status = .Running := by
    simp [hsNextEq, AsmCore.SyscallResult.retVal, s, MtState.toThreadSingle, hrun]
  have hpc' : sNext.pc = s.pc + 4#64 := by simp [hsNextEq, AsmCore.SyscallResult.retVal]
  have hrb' : MachineRegs.ofState sNext = { rb with x0 := ret } := by
    have hw := MachineRegs.ofState_writeReg64 s Reg.x0 ret
    rw [hrb] at hw
    rw [hsNextEq]; exact hw
  have hmem' : sNext.mem = mem' := by simp [hsNextEq, AsmCore.SyscallResult.retVal]
  have hos' : sNext.os = os' := by simp [hsNextEq, AsmCore.SyscallResult.retVal]
  have htp' : sNext.tpidrEl0 = ts.tpidrEl0 := by simp [hsNextEq, s, MtState.toThreadSingle]
  have hdit' : sNext.dit = ts.dit := by simp [hsNextEq, s, MtState.toThreadSingle]
  have hfpcr' : sNext.fpcr = ts.fpcr := by simp [hsNextEq, s, MtState.toThreadSingle]
  have hexcl' : sNext.exclFails = ts.exclFails := by simp [hsNextEq, s, MtState.toThreadSingle]
  have hic' : sNext.icache = ms.shared.icache := by simp [hsNextEq, s, MtState.toThreadSingle]
  have hmovNext : sNext.sve.pendingMovprfx = none := by rw [hsNextEq]; exact hmov'
  have hzvaNext : sNext.zvaGranule = ms.shared.zvaGranule := by rw [hsNextEq]; rfl
  have hcacheNext : sNext.cacheLine = ms.shared.cacheLine := by rw [hsNextEq]; rfl
  let ms' : GhostMtState := ms.applyThreadSingle tid ts sNext none true
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts sNext none true :=
    ms_applyThreadSingle_of_lthreads hl
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts sNext none true
  have hsig' : MtSigStateInv ms' :=
    mtSigStateInv_of_sigs_eq hts hsig
      (hos' ▸ hrlim) (hos' ▸ hsm) (hos' ▸ hsp)
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc', show s.pc = pc from hpc]
  refine bupd_step (mtStateAuth_update_regs_linux_apply (Extra := Extra) hts
      (hmem' ▸ hva') hsig' hshPre hshPost hcodePre hcodePost hrb'
      htp' hdit' hfpcr' (by rw [hexcl']) (fun a => by rw [hic'])
      (hmem' ▸ hfrozen)
      (fun frame _ hmr => hmem' ▸ hos' ▸ hupd frame hmr)
      hmovNext hzvaNext hcacheNext (hcpu := by rw [hsNextEq]; rfl))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ exclMonAt tid r ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step (exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
      (s' := sNext) (newMon := none) (r := r))
    (R := iprop(ownMtStateAuth ms' ∗
      regsOwnAt tid { rb with x0 := ret } ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost)) ∗
      codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step_traceChan tr (mtStepEffects Program.pureMem ms.ms os
      (ms.ms.applyThreadSingle os ts sNext none true)) rem
    (R := iprop(ownExclMonAuth ms' ∗ exclMonAt tid none ∗
      ownMtStateAuth ms' ∗
      regsOwnAt tid { rb with x0 := ret } ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost)) ∗
      codeWord pc svc0WordU ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms_eq, hstep_rel⟩ ?_
  have hnext : ¬ (ms'.nextTid > ms.nextTid) := Nat.lt_irrefl _
  simp only [htn, hnext, ↓reduceIte]
  refine (entails_of_eq (Q := iprop(
    (ownMtStateAuth ms' ∗
     ownSpawnAuth (mtIsMultiThreaded ms) ∗
     ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os
       (ms.ms.applyThreadSingle os ts sNext none true)) rem' ∗
     blockedRegsPoolU ms (ms.nextTid - 1) ∗
     ownExclMonAuth ms') ∗
    (exclMonAt tid none ∗ regsOwnAt tid { rb with x0 := ret } ∗
     ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) ∗
    (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans ?_
  refine sep_mono (mtStateInterpStop_applyThreadSingle_running hwf hge hts hrun haw hrun') ?_
  refine (sep_elim_left.trans ?_)
  have hex1 :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) ⊢
      iprop(∃ fPost0 : LinuxMemFrag, ⌜Post ret fPost0⌝ ∗
            regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0))) :=
    exists_intro_trans fPost (mtU_sep_pure_intro_l hpost .rfl)
  have hex2 :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost))) ⊢
      iprop(∃ ret0 fPost0, ⌜Post ret0 fPost0⌝ ∗
            regsOwnAt tid { rb with x0 := ret0 } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0))) :=
    exists_intro_trans ret hex1
  refine (sep_emp.mpr.trans (sep_mono ?_ ?_))
  · exact mtU_sep_pure_intro_l trivial (sep_mono .rfl hex2)
  · exact (sep_emp.mpr.trans (sep_mono wokenRegsPoolU_applyThreadSingle .rfl))

/-! ## 4. Unified Single-Step Rules for `eventfd2`, `epoll_create1`, `epoll_ctl`, `eventfd` R/W, & `epoll_pwait` -/

/-- Atomic single-step rule for `SYS_EVENTFD2` (`19`) allocating a fresh `eventfd` descriptor
    from `mtFdCredit 1`. -/
theorem wpOneStep_eventfd2 {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EVENTFD2)
    (hflags : (rb.x1.truncate 32 &&& ~~~EFD_FLAGS_SET) = 0#32) :
    let flags := rb.x1.truncate 32
    let efdEntry : FdEntry :=
      { accMode := .rdwr
        cloexec := (flags &&& EFD_CLOEXEC) != 0#32
        nonblock := (flags &&& EFD_NONBLOCK) != 0#32
        kind := FdKind.eventfd {
          count := (rb.x0.truncate 32).zeroExtend 64
          semaphore := (flags &&& EFD_SEMAPHORE) != 0#32
        } }
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          mtStdin rem ∗ mtFdCredit 1) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 fd } ∗
            mtStdin rem ∗ mtFdOwn (BitVec.ofNat 64 fd) (.own 1) efdEntry)) := by
  intro flags efdEntry
  let fPre : LinuxMemFrag := LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdCredit 1
  let Post : BitVec 64 → LinuxMemFrag → Prop := fun ret f =>
    ∃ fd : Nat, (3 ≤ fd ∧ fd < FsState.maxOpenFds) ∧
      ret = BitVec.ofNat 64 fd ∧
      f = LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) efdEntry
  have hpreEq : iprop(mtStdin (Extra := Extra) rem ∗ mtFdCredit 1) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) := by
    simp only [mtStdin, mtFdCredit, fPre, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragStdin, AtomSep.ofLinux_fragFdCredit]
  have hbase := wpOneStep_pureMem_det_linux_ro (Extra := Extra) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (nr := SYS_EVENTFD2) (rb := rb) (fPre := fPre) (Post := Post)
    halign hnr (by rw [isMtSpecialSyscall_eq]; decide) (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (codeMem_op_none rfl rfl)
    (fun s _ _ hrb _ hlin => by
      have hnc := linuxMemRel_stdin_noClosedStdio (linuxMemRel_mono_left hlin)
      obtain ⟨fd, hrange, halloc, hnone⟩ := linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_right hlin)
      have halloc0 : s.os.fs.allocFdFrom 0 = some (BitVec.ofNat 64 fd) := by
        rw [allocFdFrom_zero_eq_allocFd_of_noClosed hnc, halloc]
      let fdBv := BitVec.ofNat 64 fd
      let os' := s.os.setFs (s.os.fs.setFd fdBv (some efdEntry))
      let fPost : LinuxMemFrag :=
        LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn fdBv (.own 1) efdEntry
      refine ⟨fdBv, os', fPost, sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩,
        codeMem_op_none rfl rfl, ⟨fd, hrange, rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_⟩
      · intro sRaw
        have hx8 : s.readReg64 Reg.x8 = SYS_EVENTFD2 := by
          rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
        have hx0 : s.readReg64 Reg.x0 = rb.x0 := by
          rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        have hx1 : s.readReg64 Reg.x1 = rb.x1 := by
          rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        rw [syscall_standard_eventfd2 hx8]
        unfold Arm64.execEventfd2 AsmCore.execEventfd2
        dsimp only [arm64Args]
        rw [hx0, hx1]
        change sRaw = Arm64.applySyscallResult s
            (if (flags &&& ~~~EFD_FLAGS_SET) != 0#32 then _ else _) ↔ _
        simp only [flags, hflags, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, halloc0]
        rfl
      · intro frame hmr
        have hswap : (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdCredit 1) • frame =
            LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragStdin rem • frame) := by
          rw [ORA.comm (x := LinuxMemFrag.fragStdin rem), ← ORA.assoc]
        have hswap' : (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn fdBv (.own 1) efdEntry) • frame =
            LinuxMemFrag.fragFdOwn fdBv (.own 1) efdEntry • (LinuxMemFrag.fragStdin rem • frame) := by
          rw [ORA.comm (x := LinuxMemFrag.fragStdin rem), ← ORA.assoc]
        rw [hswap] at hmr
        rw [hswap']
        exact linuxMemRel_alloc_fd hrange hnone hmr)
  refine (entails_of_eq (Q := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)))) (by rw [← hpreEq])).trans ?_
  refine hbase.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_mono .rfl (exists_elim fun ret => exists_elim fun fPost =>
    mtU_sep_pure_elim_l fun ⟨fd, hrange, hret, hfPost⟩ => ?_)
  subst hret; subst hfPost
  have hbody :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := BitVec.ofNat 64 fd } ∗
        ownMtFrag (atTid mainTid (AtomSep.ofLinux
          (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) efdEntry)))) ⊢
      iprop(⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
        regsOwnAt tid { rb with x0 := BitVec.ofNat 64 fd } ∗
        mtStdin rem ∗ mtFdOwn (BitVec.ofNat 64 fd) (.own 1) efdEntry) := by
    refine mtU_sep_pure_intro_l hrange ?_
    simp only [mtStdin, mtFdOwn, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragStdin, AtomSep.ofLinux_fragFdOwn]
    exact .rfl
  exact exists_intro_trans fd hbody

/-- Atomic single-step rule for `SYS_EPOLL_CREATE1` (`20`) allocating a fresh `epoll` descriptor
    from `mtFdCredit 1`. -/
theorem wpOneStep_epoll_create1 {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EPOLL_CREATE1)
    (hflags : (rb.x0.truncate 32 &&& ~~~EPOLL_CLOEXEC) = 0#32) :
    let flags := rb.x0.truncate 32
    let epEntry : FdEntry :=
      { accMode := .rdwr
        cloexec := (flags &&& EPOLL_CLOEXEC) != 0#32
        kind := FdKind.epoll {} }
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          mtStdin rem ∗ mtFdCredit 1) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 fd } ∗
            mtStdin rem ∗ mtFdOwn (BitVec.ofNat 64 fd) (.own 1) epEntry)) := by
  intro flags epEntry
  let fPre : LinuxMemFrag := LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdCredit 1
  let Post : BitVec 64 → LinuxMemFrag → Prop := fun ret f =>
    ∃ fd : Nat, (3 ≤ fd ∧ fd < FsState.maxOpenFds) ∧
      ret = BitVec.ofNat 64 fd ∧
      f = LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) epEntry
  have hpreEq : iprop(mtStdin (Extra := Extra) rem ∗ mtFdCredit 1) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) := by
    simp only [mtStdin, mtFdCredit, fPre, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragStdin, AtomSep.ofLinux_fragFdCredit]
  have hbase := wpOneStep_pureMem_det_linux_ro (Extra := Extra) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (nr := SYS_EPOLL_CREATE1) (rb := rb) (fPre := fPre) (Post := Post)
    halign hnr (by rw [isMtSpecialSyscall_eq]; decide) (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (codeMem_op_none rfl rfl)
    (fun s _ _ hrb _ hlin => by
      have hnc := linuxMemRel_stdin_noClosedStdio (linuxMemRel_mono_left hlin)
      obtain ⟨fd, hrange, halloc, hnone⟩ := linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_right hlin)
      have halloc0 : s.os.fs.allocFdFrom 0 = some (BitVec.ofNat 64 fd) := by
        rw [allocFdFrom_zero_eq_allocFd_of_noClosed hnc, halloc]
      let fdBv := BitVec.ofNat 64 fd
      let os' := s.os.setFs (s.os.fs.setFd fdBv (some epEntry))
      let fPost : LinuxMemFrag :=
        LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn fdBv (.own 1) epEntry
      refine ⟨fdBv, os', fPost, sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩,
        codeMem_op_none rfl rfl, ⟨fd, hrange, rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_⟩
      · intro sRaw
        have hx8 : s.readReg64 Reg.x8 = SYS_EPOLL_CREATE1 := by
          rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
        have hx0 : s.readReg64 Reg.x0 = rb.x0 := by
          rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        rw [syscall_standard_epoll_create1 hx8]
        unfold Arm64.execEpollCreate1 AsmCore.execEpollCreate1
        dsimp only [arm64Args]
        rw [hx0]
        change sRaw = Arm64.applySyscallResult s
            (if (flags &&& ~~~EPOLL_CLOEXEC) != 0#32 then _ else _) ↔ _
        simp only [flags, hflags, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, halloc0]
        rfl
      · intro frame hmr
        have hswap : (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdCredit 1) • frame =
            LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragStdin rem • frame) := by
          rw [ORA.comm (x := LinuxMemFrag.fragStdin rem), ← ORA.assoc]
        have hswap' : (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn fdBv (.own 1) epEntry) • frame =
            LinuxMemFrag.fragFdOwn fdBv (.own 1) epEntry • (LinuxMemFrag.fragStdin rem • frame) := by
          rw [ORA.comm (x := LinuxMemFrag.fragStdin rem), ← ORA.assoc]
        rw [hswap] at hmr
        rw [hswap']
        exact linuxMemRel_alloc_fd hrange hnone hmr)
  refine (entails_of_eq (Q := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)))) (by rw [← hpreEq])).trans ?_
  refine hbase.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_mono .rfl (exists_elim fun ret => exists_elim fun fPost =>
    mtU_sep_pure_elim_l fun ⟨fd, hrange, hret, hfPost⟩ => ?_)
  subst hret; subst hfPost
  have hbody :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := BitVec.ofNat 64 fd } ∗
        ownMtFrag (atTid mainTid (AtomSep.ofLinux
          (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) epEntry)))) ⊢
      iprop(⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
        regsOwnAt tid { rb with x0 := BitVec.ofNat 64 fd } ∗
        mtStdin rem ∗ mtFdOwn (BitVec.ofNat 64 fd) (.own 1) epEntry) := by
    refine mtU_sep_pure_intro_l hrange ?_
    simp only [mtStdin, mtFdOwn, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragStdin, AtomSep.ofLinux_fragFdOwn]
    exact .rfl
  exact exists_intro_trans fd hbody

private theorem lookupFdSlot_of_dyn_fd {fs : FsState} {raw : BitVec 32} {fd : BitVec 64}
    {desc : FdEntry}
    (hfd : raw.zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hs : fs.fds fd = some desc) :
    ∃ slot ofd, fs.lookupFdSlot raw = .ok (fd, slot, ofd) ∧
      FdEntry.ofSlotOfd slot ofd = desc := by
  have hmax : FsState.maxOpenFds = 1024 := rfl
  have hraw : raw.toNat = fd.toNat := by
    have := congrArg BitVec.toNat hfd
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at this
    have hlt := raw.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hnonneg : raw.slt 0#32 = false := by
    have hlt : ¬ (raw.toInt < (0#32 : BitVec 32).toInt) := by
      have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
      have : raw.toInt = (raw.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * raw.toNat < 2 ^ 32 by omega]
      omega
    cases h : raw.slt 0#32 with
    | false => rfl
    | true => exact absurd (BitVec.slt_iff_toInt_lt.mp h) hlt
  obtain ⟨slot, ofd, hsl, _, _, heq⟩ :=
    AtomSep.fs_lookupFdSlot_eq_ok_of_fds (rawFd := raw) hnonneg (by rw [hfd]; exact hs)
  exact ⟨slot, ofd, hfd ▸ hsl, heq⟩

private theorem lookupFd_of_dyn_fd {fs : FsState} {raw : BitVec 32} {fd : BitVec 64}
    {desc : FdEntry}
    (hfd : raw.zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hs : fs.fds fd = some desc) :
    fs.lookupFd raw = .ok (fd, desc) := by
  obtain ⟨slot, ofd, hsl, heq⟩ := lookupFdSlot_of_dyn_fd hfd hrange hs
  unfold FsState.lookupFd
  rw [hsl]
  dsimp only
  rw [heq]

private theorem read32_of_ptsTo_bytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : 4 ≤ bs.length)
    (hbytes : ∀ (k : Nat) (hk : k < bs.length), m.read8 (addr + BitVec.ofNat 64 k) = bs[k]'hk) :
    m.read32 addr = word32OfBytesLE bs 0 := by
  have h0 := hbytes 0 (by omega)
  have h1 := hbytes 1 (by omega)
  have h2 := hbytes 2 (by omega)
  have h3 := hbytes 3 (by omega)
  unfold Mem.read32 word32OfBytesLE
  rw [h0, h1, h2, h3]
  simp only [List.getD, List.getElem?_eq_getElem (by omega : 0 < bs.length),
    List.getElem?_eq_getElem (by omega : 1 < bs.length),
    List.getElem?_eq_getElem (by omega : 2 < bs.length),
    List.getElem?_eq_getElem (by omega : 3 < bs.length), Option.getD_some]

private theorem bitvec_append8_assoc (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) :
    b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 =
      (b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw32 : (8 + 8 + 8 + 8 : Nat) = 32 := rfl
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · simp only [BitVec.getLsbD_append, hw32, show i < 8 by omega, show i < 32 by omega, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, hw32, show ¬ i < 8 by omega, show i < 32 by omega,
      show i - 8 < 8 by omega, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, hw32, show ¬ i < 8 by omega, show i < 32 by omega,
      show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, hw32, show ¬ i < 8 by omega, show i < 32 by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, hw32, show ¬ i < 8 by omega, show ¬ i < 32 by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 = i - 32 by omega, ↓reduceIte]

private theorem word64OfBytesLE_leBytes64 (d : BitVec 64) :
    word64OfBytesLE (leBytes64 d) 0 = d := by
  unfold word64OfBytesLE word32OfBytesLE leBytes64
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw32 : (8 + 8 + 8 + 8 : Nat) = 32 := rfl
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show i < 8 by omega,
      show i < 32 by omega, Nat.zero_add, decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 8 by omega,
      show i < 32 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 8 by omega,
      show i < 32 by omega, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
      show 16 + (i - 8 - 8) = i by omega, decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 8 by omega,
      show i < 32 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 32 by omega,
      show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 32 by omega,
      show ¬ i - 32 < 8 by omega, show i - 32 - 8 < 8 by omega, show 40 + (i - 32 - 8) = i by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 32 by omega,
      show ¬ i - 32 < 8 by omega, show ¬ i - 32 - 8 < 8 by omega,
      show i - 32 - 8 - 8 < 8 by omega, show 48 + (i - 32 - 8 - 8) = i by omega,
      decide_true, Bool.true_and, ↓reduceIte]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hw32, show ¬ i < 32 by omega,
      show ¬ i - 32 < 8 by omega, show ¬ i - 32 - 8 < 8 by omega,
      show ¬ i - 32 - 8 - 8 < 8 by omega, show i - 32 - 8 - 8 - 8 < 8 by omega,
      show 56 + (i - 32 - 8 - 8 - 8) = i by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem word64OfBytesLE_append_left (xs ys : List (BitVec 8)) :
    word64OfBytesLE (xs ++ ys) xs.length = word64OfBytesLE ys 0 := by
  have hg : ∀ k, (xs ++ ys).getD (xs.length + k) 0#8 = ys.getD k 0#8 := fun k => by
    simp only [List.getD, List.getElem?_append_right (Nat.le_add_right xs.length k),
      Nat.add_sub_cancel_left]
  unfold word64OfBytesLE word32OfBytesLE
  simp only [Nat.add_assoc, Nat.zero_add]
  rw [show xs.length = xs.length + 0 from (Nat.add_zero _).symm,
    hg 0, hg 1, hg 2, hg 3, hg 4, hg 5, hg 6, hg 7]

private theorem read64_of_ptsTo_bytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (hlen : off + 8 ≤ bs.length)
    (hbytes : ∀ (k : Nat) (hk : k < bs.length), m.read8 (addr + BitVec.ofNat 64 k) = bs[k]'hk) :
    m.read64 (addr + BitVec.ofNat 64 off) = word64OfBytesLE bs off := by
  have hb : ∀ j (hj : j < 8), m.read8 (addr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = bs[off + j]'(by omega) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hbytes (off + j) (by omega)
  have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  unfold Mem.read64 word64OfBytesLE word32OfBytesLE
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.add_assoc, List.getD,
    List.getElem?_eq_getElem (by omega : off < bs.length),
    List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 4 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 5 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 6 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 7 < bs.length),
    Option.getD_some]
  exact bitvec_append8_assoc _ _ _ _ _ _ _ _

private theorem allPerm_r_of_canRead {m : Memory} (n : Nat) (addr : BitVec 64)
    (h : m.canRead addr n = true) : m.allPerm (·.r) addr n = true := by
  unfold Mem.canRead at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

private theorem allPerm_nth {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (addr : BitVec 64) (k : Nat),
      k < n → m.allPerm p addr n = true → p (m.perm (addr + BitVec.ofNat 64 k)) = true
  | 0, _, _, hk, _ => by omega
  | n + 1, addr, 0, _, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    simpa using h.1
  | n + 1, addr, k + 1, hk, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have ih := allPerm_nth n (addr + 1#64) k (by omega) h.2
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] using ih

private theorem allPerm_drop {m : Memory} {p : Option Perm → Bool} :
    ∀ (k n : Nat) (addr : BitVec 64),
      m.allPerm p addr (k + n) = true → m.allPerm p (addr + BitVec.ofNat 64 k) n = true
  | 0, _, addr, h => by simpa using h
  | k + 1, n, addr, h => by
    have h1 : m.allPerm p addr ((k + n) + 1) = true := by
      simpa [Nat.succ_add, Nat.add_assoc] using h
    simp only [Mem.allPerm, Bool.and_eq_true] at h1
    have ih := allPerm_drop k n (addr + 1#64) h1.2
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] using ih

private theorem allPerm_take {m : Memory} {p : Option Perm → Bool} :
    ∀ (n k : Nat) (addr : BitVec 64),
      m.allPerm p addr (n + k) = true → m.allPerm p addr n = true
  | 0, _, _, _ => rfl
  | n + 1, k, addr, h => by
    have h1 : m.allPerm p addr ((n + k) + 1) = true := by
      simpa [Nat.succ_add, Nat.add_assoc] using h
    simp only [Mem.allPerm, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, allPerm_take n k (addr + 1#64) h1.2⟩

private theorem canWrite_drop {m : Memory} (k n : Nat) (addr : BitVec 64)
    (h : m.canWrite addr (k + n) = true) : m.canWrite (addr + BitVec.ofNat 64 k) n = true :=
  allPerm_drop k n addr h

private theorem canWrite_take {m : Memory} (n k : Nat) (addr : BitVec 64)
    (h : m.canWrite addr (n + k) = true) : m.canWrite addr n = true :=
  allPerm_take n k addr h

private theorem userVaMapped_le_of_canRead {m : Memory} {addr : BitVec 64} {n : Nat}
    (hva : UserVaMapped m) (hcr : m.canRead addr n = true) (hn : 0 < n)
    (hnowrap : addr.toNat + n ≤ 2 ^ 64) :
    addr.toNat + n ≤ USER_VA_LIMIT := by
  have hlast : (m.perm (addr + BitVec.ofNat 64 (n - 1))).mapped = true := by
    have hperm := allPerm_nth n addr (n - 1) (by omega) (allPerm_r_of_canRead n addr hcr)
    cases hp : m.perm (addr + BitVec.ofNat 64 (n - 1)) with
    | none => simp [hp] at hperm
    | some _ => rfl
  have hlt := hva (addr + BitVec.ofNat 64 (n - 1)) hlast
  have hadd : (addr + BitVec.ofNat 64 (n - 1)).toNat = addr.toNat + (n - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (n - 1) % 2 ^ 64 = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Atomic single-step rule for `SYS_EPOLL_CTL` (`21`) with `EPOLL_CTL_ADD` registering an
    `eventfd` descriptor onto an `epoll` instance. -/
theorem wpOneStep_epoll_ctl_add_eventfd {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc epfd efd : BitVec 64} {rb : MachineRegs}
    {epEntry efdEntry : FdEntry} {ep : EpollDesc} {desc : EventfdDesc}
    {dqEfd dqEv : DFrac} {evBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EPOLL_CTL)
    (hepfd : (rb.x0.truncate 32).zeroExtend 64 = epfd)
    (heprange : 3 ≤ epfd.toNat ∧ epfd.toNat < FsState.maxOpenFds)
    (hop : rb.x1.truncate 32 = EPOLL_CTL_ADD)
    (hefd : (rb.x2.truncate 32).zeroExtend 64 = efd)
    (hefdrange : 3 ≤ efd.toNat ∧ efd.toNat < FsState.maxOpenFds)
    (hne : efd ≠ epfd)
    (hepKind : epEntry.kind = FdKind.epoll ep)
    (hefdKind : efdEntry.kind = FdKind.eventfd desc)
    (hnotmem : ep.find? efd = none)
    (hevNowrap : rb.x3.toNat + 16 ≤ 2 ^ 64)
    (hevLen : evBs.length = 16)
    (hnoOneshot : (word32OfBytesLE evBs 0 &&& EPOLLONESHOT) = 0#32)
    (hnoExcl : (word32OfBytesLE evBs 0 &&& EPOLLEXCLUSIVE) = 0#32) :
    let evMask := (word32OfBytesLE evBs 0 &&& ~~~EPOLLWAKEUP) ||| EPOLLERR ||| EPOLLHUP
    let epEntry' : FdEntry :=
      { epEntry with kind := FdKind.epoll (ep.add efd { events := evMask, data := word64OfBytesLE evBs 8 }) }
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          mtFdOwn epfd (.own 1) epEntry ∗ mtFdOwn efd dqEfd efdEntry ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x3 dqEv evBs))) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with x0 := 0#64 } ∗
          mtFdOwn epfd (.own 1) epEntry' ∗ mtFdOwn efd dqEfd efdEntry ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x3 dqEv evBs)))) := by
  intro evMask epEntry'
  let fRest : LinuxMemFrag :=
    LinuxMemFrag.fragFdOwn efd dqEfd efdEntry • LinuxMemFrag.fragPtsTo rb.x3 dqEv evBs
  let fPre : LinuxMemFrag := LinuxMemFrag.fragFdOwn epfd (.own 1) epEntry • fRest
  let fPost0 : LinuxMemFrag := LinuxMemFrag.fragFdOwn epfd (.own 1) epEntry' • fRest
  have hshRest : SharedLinuxOnly fRest := sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have hcRest : fRest.codeMem = fun _ => none := codeMem_op_none rfl rfl
  have hpreEq : iprop(mtFdOwn (Extra := Extra) epfd (.own 1) epEntry ∗
      mtFdOwn efd dqEfd efdEntry ∗ ownMtFrag (atTid mainTid (fragPtsTo rb.x3 dqEv evBs))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) := by
    simp only [mtFdOwn, fPre, fRest, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
  have hpostEq : iprop(mtFdOwn (Extra := Extra) epfd (.own 1) epEntry' ∗
      mtFdOwn efd dqEfd efdEntry ∗ ownMtFrag (atTid mainTid (fragPtsTo rb.x3 dqEv evBs))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0)) := by
    simp only [mtFdOwn, fPost0, fRest, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
  have hbase := wpOneStep_pureMem_det_linux_ro (Extra := Extra) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (nr := SYS_EPOLL_CTL) (rb := rb) (fPre := fPre)
    (Post := fun ret f => ret = 0#64 ∧ f = fPost0)
    halign hnr (by rw [isMtSpecialSyscall_eq]; decide) (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ hshRest)
    (codeMem_op_none rfl hcRest)
    (fun s _ _ hrb hva hlin => by
      have hepFs := (linuxMemRel_fd_eq_of_ne_stdio (by simp [hepKind]) (linuxMemRel_mono_left hlin)).2.2
      have hefdFs := (linuxMemRel_fd_eq_of_ne_stdio (by simp [hefdKind]) (linuxMemRel_mono_left (linuxMemRel_mono_right hlin))).2.2
      have hptsRel := linuxMemRel_mono_right (linuxMemRel_mono_right hlin)
      have hcr : s.mem.canRead rb.x3 16 = true := by
        simpa [hevLen] using linuxMemRel_ptsTo_canRead hptsRel
      have hbytes := linuxMemRel_ptsTo_bytes hptsRel
      have hread8 : ∀ (k : Nat) (hk : k < evBs.length),
          s.mem.read8 (rb.x3 + BitVec.ofNat 64 k) = evBs[k]'hk := fun k hk => (hbytes k hk).2.1
      have hvaEv : rb.x3.toNat + 16 ≤ USER_VA_LIMIT :=
        userVaMapped_le_of_canRead hva hcr (by omega) hevNowrap
      have hpermEv : s.mem.allPerm (·.r) rb.x3 16 = true := allPerm_r_of_canRead 16 rb.x3 hcr
      have hreadEv : readEpollEvent arm64Abi s.mem rb.x3 =
          .ok { events := word32OfBytesLE evBs 0, data := word64OfBytesLE evBs 8 } := by
        unfold readEpollEvent
        have hsz : epollEventSize arm64Abi = 16 := rfl
        have hdoff : epollEventDataOff arm64Abi = 8#64 := rfl
        have hnw_b : decide (rb.x3.toNat + 16 ≤ 2 ^ 64) = true := decide_eq_true hevNowrap
        simp only [hsz, hdoff, hnw_b, hpermEv, hcr, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        rw [read32_of_ptsTo_bytes (by omega) hread8, read64_of_ptsTo_bytes (off := 8) (by omega) hread8]
      let os' := s.os.setFs (s.os.fs.setFd epfd (some epEntry'))
      refine ⟨0#64, os', fPost0, sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ hshRest,
        codeMem_op_none rfl hcRest, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_⟩
      · intro sRaw
        have hx8 : s.readReg64 Reg.x8 = SYS_EPOLL_CTL := by
          rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
        have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        have hx3 : s.readReg64 Reg.x3 = rb.x3 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        rw [syscall_standard_epoll_ctl hx8]
        unfold Arm64.execEpollCtl AsmCore.execEpollCtl
        dsimp only [arm64Args]
        rw [hx0, hx1, hx2, hx3, hop]
        have hlkEp := lookupFd_of_dyn_fd hepfd heprange hepFs
        have hlkEfd := lookupFd_of_dyn_fd hefd hefdrange hefdFs
        rw [hlkEp, hlkEfd]
        have hne_b : (epfd == efd) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
        have hnoOneshot' : ((word32OfBytesLE evBs 0 &&& ~~~EPOLLWAKEUP) &&& EPOLLONESHOT != 0#32) = false := by
          have : (word32OfBytesLE evBs 0 &&& ~~~EPOLLWAKEUP) &&& EPOLLONESHOT = 0#32 := by
            rw [BitVec.and_assoc, BitVec.and_comm (~~~EPOLLWAKEUP), ← BitVec.and_assoc, hnoOneshot]
            decide
          rw [this]; rfl
        have hnoExcl' : ((word32OfBytesLE evBs 0 &&& ~~~EPOLLWAKEUP) &&& EPOLLEXCLUSIVE != 0#32) = false := by
          have : (word32OfBytesLE evBs 0 &&& ~~~EPOLLWAKEUP) &&& EPOLLEXCLUSIVE = 0#32 := by
            rw [BitVec.and_assoc, BitVec.and_comm (~~~EPOLLWAKEUP), ← BitVec.and_assoc, hnoExcl]
            decide
          rw [this]; rfl
        simp only [show (EPOLL_CTL_ADD != EPOLL_CTL_DEL) = true from rfl,
          show (EPOLL_CTL_ADD == EPOLL_CTL_ADD) = true from rfl,
          hepKind, hefdKind, hne_b, hreadEv, hnoOneshot', hnoExcl', hnotmem,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
      · intro frame hmr
        have hne1 : epfd ≠ 1#64 := fun h => by subst h; simp at heprange
        have hne2 : epfd ≠ 2#64 := fun h => by subst h; simp at heprange
        dsimp only [fPre, fPost0] at hmr ⊢
        rw [← ORA.assoc] at hmr ⊢
        exact linuxMemRel_upd_dyn_fd hne1 hne2 (by simp [hepKind]) hmr)
  refine (entails_of_eq (Q := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)))) (by rw [← hpreEq])).trans ?_
  refine hbase.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_mono .rfl (exists_elim fun ret => exists_elim fun fPost =>
    mtU_sep_pure_elim_l fun ⟨hret, hfPost⟩ => ?_)
  subst hret; subst hfPost
  rw [← hpostEq]

/-- Atomic single-step rule for non-blocking `SYS_WRITE` (`64`) on an `eventfd` (`count = 8`,
    payload `val ≠ ULLONG_MAX`): either adds `val` returning `8` (preserving `count' ≠ ULLONG_MAX`)
    or returns `-EAGAIN` on overflow leaving `count` unchanged. -/
theorem wpOneStep_eventfd_write_nonblock {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc efd : BitVec 64} {rb : MachineRegs}
    {efdEntry : FdEntry} {desc : EventfdDesc} {dqBuf : DFrac} {valBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hefd : (rb.x0.truncate 32).zeroExtend 64 = efd)
    (hefdrange : 3 ≤ efd.toNat ∧ efd.toNat < FsState.maxOpenFds)
    (hcnt8 : rb.x2 = 8#64)
    (hacc : efdEntry.accMode.canWrite = true)
    (hnb : efdEntry.nonblock = true)
    (hkind : efdEntry.kind = FdKind.eventfd desc)
    (hbufNowrap : rb.x1.toNat + 8 ≤ 2 ^ 64)
    (hvalLen : valBs.length = 8)
    (hvalNeMax : word64OfBytesLE valBs 0 ≠ 0xffffffffffffffff#64) :
    let val := word64OfBytesLE valBs 0
    let fits : Bool := val.ult (0xffffffffffffffff#64 - desc.count)
    let ret : BitVec 64 := if fits then 8#64 else -AsmCore.EAGAIN
    let desc' : EventfdDesc := if fits then { desc with count := desc.count + val } else desc
    let efdEntry' : FdEntry := { efdEntry with kind := FdKind.eventfd desc' }
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          mtFdOwn efd (.own 1) efdEntry ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x1 dqBuf valBs))) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with x0 := ret } ∗
          mtFdOwn efd (.own 1) efdEntry' ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x1 dqBuf valBs)))) := by
  intro val fits ret desc' efdEntry'
  let fBuf : LinuxMemFrag := LinuxMemFrag.fragPtsTo rb.x1 dqBuf valBs
  let fPre : LinuxMemFrag := LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry • fBuf
  let fPost0 : LinuxMemFrag := LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry' • fBuf
  have hpreEq : iprop(mtFdOwn (Extra := Extra) efd (.own 1) efdEntry ∗
      ownMtFrag (atTid mainTid (fragPtsTo rb.x1 dqBuf valBs))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) := by
    simp only [mtFdOwn, fPre, fBuf, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
  have hpostEq : iprop(mtFdOwn (Extra := Extra) efd (.own 1) efdEntry' ∗
      ownMtFrag (atTid mainTid (fragPtsTo rb.x1 dqBuf valBs))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0)) := by
    simp only [mtFdOwn, fPost0, fBuf, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
  have hbase := wpOneStep_pureMem_det_linux_ro (Extra := Extra) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (nr := SYS_WRITE) (rb := rb) (fPre := fPre)
    (Post := fun r f => r = ret ∧ f = fPost0)
    halign hnr (by rw [isMtSpecialSyscall_eq]; decide) (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (codeMem_op_none rfl rfl)
    (fun s _ _ hrb hva hlin => by
      have hefdFs := (linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) (linuxMemRel_mono_left hlin)).2.2
      have hptsRel := linuxMemRel_mono_right hlin
      have hcr : s.mem.canRead rb.x1 8 = true := by
        simpa [hvalLen] using linuxMemRel_ptsTo_canRead hptsRel
      have hbytes := linuxMemRel_ptsTo_bytes hptsRel
      have hread8 : ∀ (k : Nat) (hk : k < valBs.length),
          s.mem.read8 (rb.x1 + BitVec.ofNat 64 k) = valBs[k]'hk := fun k hk => (hbytes k hk).2.1
      have hread64 : s.mem.read64 rb.x1 = val := by
        have := read64_of_ptsTo_bytes (off := 0) (by omega) hread8
        simpa [BitVec.add_zero] using this
      have hvaBuf : rb.x1.toNat + 8 ≤ USER_VA_LIMIT :=
        userVaMapped_le_of_canRead hva hcr (by omega) hbufNowrap
      have hpermBuf : s.mem.allPerm (·.r) rb.x1 8 = true := allPerm_r_of_canRead 8 rb.x1 hcr
      let os' := if fits then s.os.setFs (s.os.fs.setFd efd (some efdEntry')) else s.os
      refine ⟨ret, os', fPost0, sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩,
        codeMem_op_none rfl rfl, ⟨rfl, rfl⟩,
        by cases hfits : fits <;> simp [os', hfits, LinuxOsState.setFs],
        by cases hfits : fits <;> simp [os', hfits, LinuxOsState.setFs],
        by cases hfits : fits <;> simp [os', hfits, LinuxOsState.setFs], ?_, ?_⟩
      · intro sRaw
        have hx8 : s.readReg64 Reg.x8 = SYS_WRITE := by
          rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
        have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
        have hx2 : s.readReg64 Reg.x2 = 8#64 := by
          rw [← MachineRegs.readReg64_ofState, hrb]; exact hcnt8
        rw [syscall_standard_write hx8]
        unfold Arm64.execWrite AsmCore.execWrite AsmCore.execWriteCommon AsmCore.execEventfdWrite
        dsimp only [arm64Args]
        rw [hx0, hx1, hx2]
        obtain ⟨slot, ofd, hlkEfd, hdescEq⟩ := lookupFdSlot_of_dyn_fd hefd hefdrange hefdFs
        rw [hlkEfd]
        dsimp only
        rw [hdescEq]
        have hva_gt : decide (rb.x1.toNat + 8 > arm64Abi.userVaLimit.toNat) = false := by
          have hlim : arm64Abi.userVaLimit.toNat = USER_VA_LIMIT := rfl
          rw [hlim, decide_eq_false_iff_not, Nat.not_lt]; exact hvaBuf
        have hnw_b : decide (rb.x1.toNat + 8 ≤ 2 ^ 64) = true := decide_eq_true hbufNowrap
        have hvalNe_b : (val == 0xffffffffffffffff#64) = false := beq_eq_false_iff_ne.mpr hvalNeMax
        have hfits_def : decide (0xffffffffffffffff - desc.count.toNat > val.toNat) = fits := by
          dsimp only [fits]
          rw [BitVec.ult]
          have hsub : (0xffffffffffffffff#64 - desc.count).toNat = 0xffffffffffffffff - desc.count.toNat := by
            rw [BitVec.toNat_sub]
            have : (0xffffffffffffffff#64 : BitVec 64).toNat = 0xffffffffffffffff := rfl
            omega
          rw [hsub]
        simp only [show (8#64).toNat = 8 from rfl,
          show (FdKind.eventfd desc == FdKind.oPath) = false from rfl,
          show (FdKind.eventfd desc == FdKind.stdio) = false from rfl,
          show (FdKind.eventfd desc == FdKind.localFile) = false from rfl,
          show (FdKind.eventfd desc == FdKind.memfd) = false from rfl,
          show (FdKind.eventfd desc == FdKind.localDir) = false from rfl,
          show (FdKind.eventfd desc == FdKind.devUrandom) = false from rfl,
          hacc, hkind, hnb, hva_gt, hnw_b, hpermBuf, hcr, hread64, hvalNe_b, hfits_def,
          bne_self_eq_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        cases hfits : fits <;> simp [os', ret, desc', efdEntry', hfits, hnb]
      · intro frame hmr
        cases hfits : fits with
        | false =>
          have heqEntry : efdEntry' = efdEntry := by
            simp only [efdEntry', desc', hfits, Bool.false_eq_true, ↓reduceIte, ← hkind]
          dsimp only [os', fPost0, fPre] at hmr ⊢
          simp only [hfits, Bool.false_eq_true, ↓reduceIte, heqEntry]
          exact hmr
        | true =>
          have hne1 : efd ≠ 1#64 := fun h => by subst h; simp at hefdrange
          have hne2 : efd ≠ 2#64 := fun h => by subst h; simp at hefdrange
          dsimp only [fPre, fPost0, os'] at hmr ⊢
          simp only [hfits, ↓reduceIte]
          rw [← ORA.assoc] at hmr ⊢
          exact linuxMemRel_upd_dyn_fd hne1 hne2 (by simp [hkind]) hmr)
  refine (entails_of_eq (Q := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)))) (by rw [← hpreEq])).trans ?_
  refine hbase.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_mono .rfl (exists_elim fun r => exists_elim fun fPost =>
    mtU_sep_pure_elim_l fun ⟨hret, hfPost⟩ => ?_)
  rw [hret, hfPost, ← hpostEq]

/-- Atomic single-step rule for non-blocking `SYS_READ` (`63`) on a non-semaphore `eventfd`
    (`count ≥ 8`): returns `-EAGAIN` when `desc.count = 0`, or writes `leBytes64 desc.count` to
    `rb.x1`, resets `count := 0`, and returns `8`. -/
theorem wpOneStep_eventfd_read_nonblock {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc efd : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {efdEntry : FdEntry} {desc : EventfdDesc} {bufBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hefd : (rb.x0.truncate 32).zeroExtend 64 = efd)
    (hefdrange : 3 ≤ efd.toNat ∧ efd.toNat < FsState.maxOpenFds)
    (hcntGe8 : 8 ≤ rb.x2.toNat)
    (hacc : efdEntry.accMode.canRead = true)
    (hnb : efdEntry.nonblock = true)
    (hkind : efdEntry.kind = FdKind.eventfd desc)
    (hnoSem : desc.semaphore = false)
    (hbufVa : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT)
    (hbufLen : bufBs.length = 8) :
    let isZero : Bool := desc.count == 0#64
    let ret : BitVec 64 := if isZero then -AsmCore.EAGAIN else 8#64
    let desc' : EventfdDesc := if isZero then desc else { desc with count := 0#64 }
    let efdEntry' : FdEntry := { efdEntry with kind := FdKind.eventfd desc' }
    let bufBs' : List (BitVec 8) := if isZero then bufBs else leBytes64 desc.count
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          exclMonAt tid r ∗
          mtFdOwn efd (.own 1) efdEntry ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs))) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          exclMonAt tid none ∗
          regsOwnAt tid { rb with x0 := ret } ∗
          mtFdOwn efd (.own 1) efdEntry' ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs')))) := by
  intro isZero ret desc' efdEntry' bufBs'
  let fPre : LinuxMemFrag :=
    LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs
  let fPost0 : LinuxMemFrag :=
    LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry' • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs'
  have hpreEq : iprop(mtFdOwn (Extra := Extra) efd (.own 1) efdEntry ∗
      ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) := by
    simp only [mtFdOwn, fPre, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
  have hpostEq : iprop(mtFdOwn (Extra := Extra) efd (.own 1) efdEntry' ∗
      ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs'))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPost0)) := by
    simp only [mtFdOwn, fPost0, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
  have hbase := wpOneStep_pureMem_rel_linux_rw (Extra := Extra) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (nr := SYS_READ) (rb := rb) (r := r) (fPre := fPre)
    (Post := fun r f => r = ret ∧ f = fPost0)
    halign hnr (by rw [isMtSpecialSyscall_eq]; decide) (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (codeMem_op_none rfl rfl)
    (fun s _ _ hrb hva hlin sRaw hsRaw => by
      have hefdFs := (linuxMemRel_fd_eq_of_ne_stdio (by simp [hkind]) (linuxMemRel_mono_left hlin)).2.2
      have hptsRel := linuxMemRel_mono_right hlin
      have hcw : s.mem.canWrite rb.x1 8 = true := by
        simpa [hbufLen] using (linuxMemRel_ptsTo_canWrite_full hptsRel).2
      have hx8 : s.readReg64 Reg.x8 = SYS_READ := by
        rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      rw [syscall_standard_read hx8] at hsRaw
      unfold Arm64.execReadRel AsmCore.execReadRel at hsRaw
      dsimp only [arm64Args] at hsRaw
      rw [hx0, hx1, hx2] at hsRaw
      have hlkEfd := lookupFd_of_dyn_fd hefd hefdrange hefdFs
      simp only [hlkEfd, hkind, show (FdKind.eventfd desc == FdKind.devUrandom) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hsRaw
      unfold AsmCore.execRead AsmCore.execEventfdRead at hsRaw
      dsimp only at hsRaw
      rw [hlkEfd] at hsRaw
      have hlt8 : decide (rb.x2.toNat < 8) = false := by
        simp only [decide_eq_false_iff_not, Nat.not_lt]; exact hcntGe8
      have hva_gt : decide (rb.x1.toNat + rb.x2.toNat > arm64Abi.userVaLimit.toNat) = false := by
        have hlim : arm64Abi.userVaLimit.toNat = USER_VA_LIMIT := rfl
        rw [hlim, decide_eq_false_iff_not, Nat.not_lt]; exact hbufVa
      simp only [hacc, hkind, hlt8, hva_gt, hnb, hnoSem, hcw,
        show (FdKind.eventfd desc == FdKind.oPath) = false from rfl,
        show (FdKind.eventfd desc == FdKind.localDir) = false from rfl,
        show (FdKind.eventfd desc == FdKind.localFile) = false from rfl,
        show (FdKind.eventfd desc == FdKind.memfd) = false from rfl,
        show (FdKind.eventfd desc == FdKind.stdio) = false from rfl,
        Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsRaw
      let mem' := if isZero then s.mem else s.mem.writeBytes rb.x1 (leBytes64 desc.count)
      let os' := if isZero then s.os else s.os.setFs (s.os.fs.setFd efd (some efdEntry'))
      refine ⟨ret, mem', os', fPost0, ?_, ?_, ?_,
        sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, codeMem_op_none rfl rfl,
        ⟨rfl, rfl⟩,
        by cases hz : isZero <;> simp [os', hz, LinuxOsState.setFs],
        by cases hz : isZero <;> simp [os', hz, LinuxOsState.setFs],
        by cases hz : isZero <;> simp [os', hz, LinuxOsState.setFs], ?_⟩
      · cases hz : isZero with
        | true =>
          simp only [isZero] at hz
          simp only [hz, ↓reduceIte] at hsRaw
          simpa [ret, mem', os', isZero, hz] using hsRaw
        | false =>
          simp only [isZero] at hz
          simp only [hz, Bool.false_eq_true, ↓reduceIte] at hsRaw
          simpa [ret, mem', os', desc', efdEntry', isZero, hz, BitVec.sub_self, hnb, hnoSem] using hsRaw
      · cases hz : isZero with
        | true => simpa [mem', hz] using hva
        | false =>
          simpa [mem', hz] using AtomSep.LinuxMem.writeBytes_userVaMapped hva rb.x1 (leBytes64 desc.count)
      · cases hz : isZero with
        | true => simp only [mem', hz, ↓reduceIte]; exact fun _ _ => rfl
        | false =>
          simp only [mem', hz, Bool.false_eq_true, ↓reduceIte]
          exact AtomSep.LinuxMem.writeBytes_keepsFrozen (by simpa [leBytes64] using hcw)
      · intro frame hmr
        cases hz : isZero with
        | true =>
          have heqE : efdEntry' = efdEntry := by simp only [efdEntry', desc', hz, ↓reduceIte, ← hkind]
          dsimp only [mem', os', fPost0, fPre, bufBs'] at hmr ⊢
          simp only [hz, ↓reduceIte, heqE]
          exact hmr
        | false =>
          have hne1 : efd ≠ 1#64 := fun h => by subst h; simp at hefdrange
          have hne2 : efd ≠ 2#64 := fun h => by subst h; simp at hefdrange
          dsimp only [mem', os', fPost0, fPre, bufBs'] at hmr ⊢
          simp only [hz, Bool.false_eq_true, ↓reduceIte]
          have hlenEq : bufBs.length = (leBytes64 desc.count).length := by simp [hbufLen, leBytes64]
          have hswap1 : (LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry •
              LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs) • frame =
              LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs •
                (LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry • frame) := by
            rw [ORA.comm (x := LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry), ← ORA.assoc]
          have hswap2 : LinuxMemFrag.fragPtsTo rb.x1 (.own 1) (leBytes64 desc.count) •
              (LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry • frame) =
              LinuxMemFrag.fragFdOwn efd (.own 1) efdEntry •
                (LinuxMemFrag.fragPtsTo rb.x1 (.own 1) (leBytes64 desc.count) • frame) := by
            rw [ORA.assoc, ORA.comm (x := LinuxMemFrag.fragPtsTo _ _ _), ← ORA.assoc]
          rw [hswap1] at hmr
          have h1 := linuxMemRel_upd_ptsTo_writeBytes hlenEq hmr
          rw [hswap2] at h1
          rw [← ORA.assoc]
          exact linuxMemRel_upd_dyn_fd hne1 hne2 (by simp [hkind]) h1)
  refine (entails_of_eq (Q := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    exclMonAt tid r ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)))) (by rw [← hpreEq])).trans ?_
  refine hbase.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_mono .rfl (sep_mono .rfl (exists_elim fun r => exists_elim fun fPost =>
    mtU_sep_pure_elim_l fun ⟨hret, hfPost⟩ => ?_))
  rw [hret, hfPost, ← hpostEq]

/-- Atomic single-step rule for `SYS_EPOLL_PWAIT` (`22`) polling an `epoll` instance watching a
    single level-triggered `eventfd` registered with `EPOLLIN` and user cookie `data = d`
    (`desc.count ≠ ULLONG_MAX`, `sigmask = NULL`). Works for all timeouts (`timeout = 0`,
    `timeout > 0`, and `timeout = -1`), requires fractional ownership of both descriptors and
    exclusive ownership of only the first 16 bytes of the output `events` array (`bufBs.length = 16`),
    and guarantees that every delivered event has exact `events = EPOLLIN` and `data = d`. -/
theorem wpOneStep_epoll_pwait_singleton_eventfd {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc epfd efd d : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {epEntry efdEntry : FdEntry} {desc : EventfdDesc} {dqEp dqEfd : DFrac}
    {bufBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EPOLL_PWAIT)
    (hepfd : (rb.x0.truncate 32).zeroExtend 64 = epfd)
    (heprange : 3 ≤ epfd.toNat ∧ epfd.toNat < FsState.maxOpenFds)
    (hepKind : epEntry.kind = FdKind.epoll
      { interest := [(efd, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := d })] })
    (hefdKind : efdEntry.kind = FdKind.eventfd desc)
    (hcntNeMax : desc.count ≠ 0xffffffffffffffff#64)
    (hmaxPos : (rb.x2.truncate 32).slt 1#32 = false)
    (hmaxLe : (rb.x2.truncate 32).toNat ≤ INT_MAX / 16)
    (hbufVa : rb.x1.toNat + (rb.x2.truncate 32).toNat * 16 ≤ USER_VA_LIMIT)
    (hsigmask : rb.x4 = 0#64)
    (hbufLen : bufBs.length = 16) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          exclMonAt tid r ∗
          mtFdOwn epfd dqEp epEntry ∗ mtFdOwn efd dqEfd efdEntry ∗
          ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs))) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          exclMonAt tid none ∗
          ∃ (ret : BitVec 64) (bufBs' : List (BitVec 8)),
            ⌜(ret = -EINTR ∧ bufBs' = bufBs) ∨
             (ret = 0#64 ∧ (rb.x3.truncate 32).slt 0#32 = false ∧ bufBs' = bufBs) ∨
             (ret = 1#64 ∧ bufBs'.length = 16 ∧
              word32OfBytesLE bufBs' 0 = EPOLLIN ∧ word64OfBytesLE bufBs' 8 = d)⌝ ∗
            regsOwnAt tid { rb with x0 := ret } ∗
            mtFdOwn epfd dqEp epEntry ∗ mtFdOwn efd dqEfd efdEntry ∗
            ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs')))) := by
  let ep : EpollDesc :=
    { interest := [(efd, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := d })] }
  let fFds : LinuxMemFrag :=
    LinuxMemFrag.fragFdOwn epfd dqEp epEntry • LinuxMemFrag.fragFdOwn efd dqEfd efdEntry
  let fPre : LinuxMemFrag := fFds • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs
  let Post : BitVec 64 → LinuxMemFrag → Prop := fun ret f =>
    ∃ bufBs' : List (BitVec 8),
      ((ret = -EINTR ∧ bufBs' = bufBs) ∨
       (ret = 0#64 ∧ (rb.x3.truncate 32).slt 0#32 = false ∧ bufBs' = bufBs) ∨
       (ret = 1#64 ∧ bufBs'.length = 16 ∧
        word32OfBytesLE bufBs' 0 = EPOLLIN ∧ word64OfBytesLE bufBs' 8 = d)) ∧
      f = fFds • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs'
  have hshFds : SharedLinuxOnly fFds := sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have hcFds : fFds.codeMem = fun _ => none := codeMem_op_none rfl rfl
  have hpreEq : iprop(mtFdOwn (Extra := Extra) epfd dqEp epEntry ∗
      mtFdOwn efd dqEfd efdEntry ∗ ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs))) =
      ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)) := by
    simp only [mtFdOwn, fPre, fFds, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
    rw [ORA.assoc]
  have hbase := wpOneStep_pureMem_rel_linux_rw (Extra := Extra) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (nr := SYS_EPOLL_PWAIT) (rb := rb) (r := r) (fPre := fPre)
    (Post := Post)
    halign hnr (by rw [isMtSpecialSyscall_eq]; decide) (by decide)
    (sharedLinuxOnly_op hshFds ⟨rfl, rfl, rfl⟩)
    (codeMem_op_none hcFds rfl)
    (fun s _ _ hrb hva hlin sRaw hsRaw => by
      have hepFs := (linuxMemRel_fd_eq_of_ne_stdio (by simp [hepKind]) (linuxMemRel_mono_left (linuxMemRel_mono_left hlin))).2.2
      have hefdFs := (linuxMemRel_fd_eq_of_ne_stdio (by simp [hefdKind]) (linuxMemRel_mono_right (linuxMemRel_mono_left hlin))).2.2
      have hptsRel := linuxMemRel_mono_right hlin
      have hcw16 : s.mem.canWrite rb.x1 16 = true := by
        simpa [hbufLen] using (linuxMemRel_ptsTo_canWrite_full hptsRel).2
      have hbytes := linuxMemRel_ptsTo_bytes hptsRel
      have hperm16 := (linuxMemRel_ptsTo_canWrite_full hptsRel).1
      have hmaxGe1 : 1 ≤ (rb.x2.truncate 32).toNat := by
        have hlt : ¬((rb.x2.truncate 32).slt 1#32 = true) := by rw [hmaxPos]; decide
        rw [BitVec.slt_iff_toInt_lt] at hlt
        have h1 : (1#32 : BitVec 32).toInt = 1 := rfl
        rw [h1] at hlt
        have : (rb.x2.truncate 32).toInt ≤ ((rb.x2.truncate 32).toNat : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
        omega
      have hx8 : s.readReg64 Reg.x8 = SYS_EPOLL_PWAIT := by
        rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx3 : s.readReg64 Reg.x3 = rb.x3 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx4 : s.readReg64 Reg.x4 = 0#64 := by
        rw [← MachineRegs.readReg64_ofState, hrb]; exact hsigmask
      rw [syscall_standard_epoll_pwait hx8] at hsRaw
      unfold Arm64.execEpollPwaitRel AsmCore.execEpollPwaitRel at hsRaw
      dsimp only [arm64Args] at hsRaw
      rw [hx0, hx1, hx2, hx3, hx4] at hsRaw
      have hlkEp := lookupFd_of_dyn_fd hepfd heprange hepFs
      rw [hlkEp] at hsRaw
      have hmaxGt : decide ((rb.x2.truncate 32).toNat > INT_MAX / epollEventSize arm64Abi) = false := by
        have hsz : epollEventSize arm64Abi = 16 := rfl
        rw [hsz, decide_eq_false_iff_not, Nat.not_lt]; exact hmaxLe
      have hva_b : decide (rb.x1.toNat + (rb.x2.truncate 32).toNat * epollEventSize arm64Abi ≤
          (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = true := by
        have hsz : epollEventSize arm64Abi = 16 := rfl
        have hlim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := rfl
        rw [hsz, hlim, decide_eq_true_eq]; exact hbufVa
      have hsup : epollInterestSupported s.os.fs ep = true := by
        unfold epollInterestSupported
        simp only [ep, List.all_cons, List.all_nil, hefdFs, hefdKind, Bool.and_true]
        decide
      have hlev : epollAllLevelEventfd s.os.fs ep = true := by
        unfold epollAllLevelEventfd
        simp only [ep, List.all_cons, List.all_nil, hefdFs, Bool.and_true]
        cases efdEntry with
        | mk ino acc app cl nb off k ds =>
          simp only at hefdKind; subst hefdKind; dsimp only; decide
      dsimp only [ep] at hsup hlev
      simp only [show (0#64 != 0#64) = false from rfl, hmaxPos, hmaxGt, hva_b,
        hepKind, hsup, hlev, Bool.not_true, Bool.false_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at hsRaw
      have deliverOne : ∀ (outEvents : List EpollEvent),
          (outEvents = [] ∨ outEvents = [{ events := EPOLLIN, data := d }]) →
          (outEvents = [] → (rb.x3.truncate 32).slt 0#32 = false) →
          ValidEpollDelivery arm64Abi s.mem s.os rb.x1 outEvents
            (fun r => sRaw = Arm64.applySyscallResult s r) →
          ∃ ret mem' os' fPost,
            sRaw = Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret) ∧
            UserVaMapped mem' ∧ AtomSep.KeepsFrozen s.mem mem' ∧
            SharedLinuxOnly fPost ∧ fPost.codeMem = (fun _ => none) ∧
            Post ret fPost ∧
            os'.rlimits = s.os.rlimits ∧
            os'.sigMask = s.os.sigMask ∧ os'.sigPending = s.os.sigPending ∧
            (∀ frame,
              LinuxMemRel AtomSep.arm64VaSlotConfig s.mem s.os (fPre • frame) →
              LinuxMemRel AtomSep.arm64VaSlotConfig mem' os' (fPost • frame)) := by
        intro outEvents hcases hnilOk hdel
        rcases hcases with rfl | rfl
        · unfold ValidEpollDelivery at hdel
          simp only [List.isEmpty_nil, ↓reduceIte] at hdel
          exact ⟨0#64, s.mem, s.os, fPre, hdel, hva, (fun _ _ => rfl),
            sharedLinuxOnly_op hshFds ⟨rfl, rfl, rfl⟩, codeMem_op_none hcFds rfl,
            ⟨bufBs, Or.inr (Or.inl ⟨rfl, hnilOk rfl, rfl⟩), rfl⟩,
            rfl, rfl, rfl, fun _ h => h⟩
        · unfold ValidEpollDelivery at hdel
          have hallW : allEpollEventsWritable arm64Abi s.mem rb.x1 1 = true := by
            unfold allEpollEventsWritable
            dsimp only
            have hsz : epollEventSize arm64Abi = 16 := rfl
            have hnw16 : rb.x1.toNat + 1 * 16 ≤ 2 ^ 64 := by
              have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
              have : rb.x1.toNat + 16 ≤ rb.x1.toNat + (rb.x2.truncate 32).toNat * 16 :=
                Nat.add_le_add_left (by omega) _
              omega
            rw [hsz, decide_eq_true hnw16, Nat.one_mul, hcw16]
          simp only [List.isEmpty_cons, List.length_singleton, hallW, Bool.false_eq_true, ↓reduceIte] at hdel
          let padBs : List (BitVec 8) := (bufBs.drop 4).take 4
          let newBs : List (BitVec 8) := leBytes32 EPOLLIN ++ padBs ++ leBytes64 d
          have hpadLen : padBs.length = 4 := by simp [padBs, hbufLen]
          have hnewLen : newBs.length = 16 := by simp [newBs, leBytes32, leBytes64, hpadLen]
          have hmemEq : writeEpollEvents arm64Abi s.mem rb.x1 [{ events := EPOLLIN, data := d }] =
              s.mem.writeBytes rb.x1 newBs := by
            simp only [writeEpollEvents, writeEpollEvent]
            rw [show epollEventDataOff arm64Abi = 8#64 from rfl]
            have hwrite32 : ∀ (m : Memory) (base : BitVec 64) (v : BitVec 32),
                m.write32 base v = m.writeBytes base (leBytes32 v) := fun m base v => by
              simp only [Mem.write32, Mem.writeBytes, leBytes32, BitVec.add_zero, BitVec.add_assoc,
                show (1#64 + 1#64 : BitVec 64) = 2#64 from rfl,
                show (2#64 + 1#64 : BitVec 64) = 3#64 from rfl]
            have hwrite64 : ∀ (m : Memory) (base : BitVec 64) (v : BitVec 64),
                m.write64 base v = m.writeBytes base (leBytes64 v) := fun m base v => by
              simp only [Mem.write64, Mem.writeBytes, leBytes64, BitVec.add_zero, BitVec.add_assoc,
                show (1#64 + 1#64 : BitVec 64) = 2#64 from rfl,
                show (2#64 + 1#64 : BitVec 64) = 3#64 from rfl,
                show (3#64 + 1#64 : BitVec 64) = 4#64 from rfl,
                show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl,
                show (5#64 + 1#64 : BitVec 64) = 6#64 from rfl,
                show (6#64 + 1#64 : BitVec 64) = 7#64 from rfl]
            rw [hwrite32, hwrite64]
            have hpadNoop : ∀ (m : Memory),
                (∀ (i : Nat) (hi : i < 4), m.perm (rb.x1 + BitVec.ofNat 64 (4 + i)) = some Perm.rw ∧
                  m.isLazyFree (rb.x1 + BitVec.ofNat 64 (4 + i)) = false ∧
                  m.read8 (rb.x1 + BitVec.ofNat 64 (4 + i)) = bufBs[4 + i]'(by omega)) →
                m.writeBytes (rb.x1 + 4#64) padBs = m := by
              intro m hm
              have hwb : ∀ (bs : List (BitVec 8)) (base : BitVec 64) (m0 : Memory),
                  (∀ (j : Nat) (hj : j < bs.length),
                    m0.perm (base + BitVec.ofNat 64 j) = some Perm.rw ∧
                    m0.isLazyFree (base + BitVec.ofNat 64 j) = false ∧
                    m0.read8 (base + BitVec.ofNat 64 j) = bs[j]'hj) →
                  m0.writeBytes base bs = m0 := by
                intro bs
                induction bs with
                | nil => intro _ _ _; rfl
                | cons b rest ih =>
                  intro base m0 h0
                  simp only [Mem.writeBytes]
                  obtain ⟨hp0, hnlf0, hr0⟩ := h0 0 (Nat.zero_lt_succ _)
                  simp only [BitVec.add_zero, List.getElem_cons_zero] at hp0 hnlf0 hr0
                  have hw0 : m0.write8 base b = m0 := by
                    apply Mem.ext; funext x
                    simp only [Mem.write8]
                    split
                    · next hx =>
                      subst hx
                      simp only [Mem.perm, Mem.isLazyFree, Mem.read8] at hp0 hnlf0 hr0
                      cases hc : m0.cells x with
                      | none => simp [hc] at hp0
                      | some cb =>
                        rcases cb with ⟨mp, oldb⟩
                        cases mp with
                        | none => simp [hc] at hp0
                        | some pv =>
                          rcases pv with ⟨p, v⟩
                          simp only [hc] at hp0 hnlf0 hr0
                          injection hp0 with hp0
                          cases v; simp only at hnlf0; subst hnlf0; subst hp0; subst hr0; rfl
                    · rfl
                  rw [hw0]
                  apply ih
                  intro j hj
                  have hnext := h0 (j + 1) (Nat.succ_lt_succ hj)
                  simpa [AtomSep.LinuxMem.add_one_add_ofNat64] using hnext
              apply hwb
              intro j hj
              have hj4 : j < 4 := by omega
              obtain ⟨hp, hnlf, hr⟩ := hm j hj4
              have hidx : padBs[j]'hj = bufBs[4 + j]'(by omega) := by
                simp [padBs]
              rw [hidx]
              simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using And.intro hp (And.intro hnlf hr)
            have hwbAppend : ∀ (m : Memory) (base : BitVec 64) (bs1 bs2 : List (BitVec 8)),
                (m.writeBytes base bs1).writeBytes (base + BitVec.ofNat 64 bs1.length) bs2 =
                  m.writeBytes base (bs1 ++ bs2) := by
              intro m base bs1 bs2
              induction bs1 generalizing m base with
              | nil => simp [Mem.writeBytes]
              | cons b rest ih =>
                simp only [List.length_cons, List.cons_append, Mem.writeBytes]
                rw [← AtomSep.LinuxMem.add_one_add_ofNat64 base rest.length]
                exact ih (m.write8 base b) (base + 1#64)
            have hm1 := hpadNoop (s.mem.writeBytes rb.x1 (leBytes32 EPOLLIN)) (fun i hi => by
              have hdiff : ((rb.x1 + BitVec.ofNat 64 (4 + i)) - rb.x1).toNat = 4 + i := by
                rw [AtomSep.LinuxMem.sub_add_ofNat64_toNat (by omega)]
              have hout : ¬ ((rb.x1 + BitVec.ofNat 64 (4 + i)) - rb.x1).toNat < (leBytes32 EPOLLIN).length := by
                rw [hdiff]; simp [leBytes32]
              have hcells := AtomSep.LinuxMem.writeBytes_cells_out s.mem rb.x1 (leBytes32 EPOLLIN)
                (by simp [leBytes32]) hout
              refine ⟨?_, ?_, ?_⟩
              · rw [AtomSep.LinuxMem.writeBytes_perm]
                exact hperm16 _ (by rw [hdiff]; omega)
              · simp only [Mem.isLazyFree, hcells]
                exact (hbytes (4 + i) (by omega)).1
              · simp only [Mem.read8, hcells]
                exact (hbytes (4 + i) (by omega)).2.1)
            have hstep1 : ((s.mem.writeBytes rb.x1 (leBytes32 EPOLLIN)).writeBytes
                (rb.x1 + 4#64) padBs).writeBytes (rb.x1 + 8#64) (leBytes64 d) =
                s.mem.writeBytes rb.x1 newBs := by
              have hlen1 : (leBytes32 EPOLLIN).length = 4 := rfl
              have hlen2 : (leBytes32 EPOLLIN ++ padBs).length = 8 := by simp [hlen1, hpadLen]
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (leBytes32 EPOLLIN).length from rfl,
                  hwbAppend,
                  show (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes32 EPOLLIN ++ padBs).length by rw [hlen2],
                  hwbAppend]
            rw [← hm1, hstep1]
          have hw32 : word32OfBytesLE newBs 0 = EPOLLIN := by
            simp [newBs, word32OfBytesLE, leBytes32]; decide +kernel
          have hw64 : word64OfBytesLE newBs 8 = d := by
            have hlen8 : (leBytes32 EPOLLIN ++ padBs).length = 8 := by simp [leBytes32, hpadLen]
            have h1 := word64OfBytesLE_append_left (leBytes32 EPOLLIN ++ padBs) (leBytes64 d)
            rw [hlen8] at h1
            exact h1.trans (word64OfBytesLE_leBytes64 d)
          let fPost1 : LinuxMemFrag := fFds • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) newBs
          refine ⟨1#64, s.mem.writeBytes rb.x1 newBs, s.os, fPost1, ?_,
            AtomSep.LinuxMem.writeBytes_userVaMapped hva rb.x1 newBs,
            AtomSep.LinuxMem.writeBytes_keepsFrozen (by simpa [hnewLen] using hcw16),
            sharedLinuxOnly_op hshFds ⟨rfl, rfl, rfl⟩, codeMem_op_none hcFds rfl,
            ⟨newBs, Or.inr (Or.inr ⟨rfl, hnewLen, hw32, hw64⟩), rfl⟩,
            rfl, rfl, rfl, ?_⟩
          · rw [hmemEq] at hdel; exact hdel
          · intro frame hmr
            have hswap1 : (fFds • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs) • frame =
                LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs • (fFds • frame) := by
              rw [ORA.comm (x := fFds), ← ORA.assoc]
            have hswap2 : (fFds • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) newBs) • frame =
                LinuxMemFrag.fragPtsTo rb.x1 (.own 1) newBs • (fFds • frame) := by
              rw [ORA.comm (x := fFds), ← ORA.assoc]
            rw [hswap1] at hmr; rw [hswap2]
            exact linuxMemRel_upd_ptsTo_writeBytes (by omega) hmr
      by_cases ht0 : (rb.x3.truncate 32 == 0#32) = true
      · simp only [ht0, ↓reduceIte] at hsRaw
        rcases hsRaw with ⟨perm, hperm, hdel⟩
        have hzero : rb.x3.truncate 32 = 0#32 := beq_iff_eq.mp ht0
        have hnonneg : (rb.x3.truncate 32).slt 0#32 = false := by rw [hzero]; rfl
        have hcases : perm.take (rb.x2.truncate 32).toNat = [] ∨
            perm.take (rb.x2.truncate 32).toNat = [{ events := EPOLLIN, data := d }] := by
          unfold epollReadyEventfdEvents at hperm
          have hready : epollReadyEventfdEvents s.os.fs
              { interest := [(efd, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := d })] } =
              if desc.count != 0#64 then [{ events := EPOLLIN, data := d }] else [] := by
            unfold epollReadyEventfdEvents
            rw [List.filterMap_cons, List.filterMap_nil]
            dsimp only
            rw [hefdFs]
            cases efdEntry with
            | mk ino acc app cl nb off k ds =>
              simp only at hefdKind; subst hefdKind; dsimp only
              unfold eventfdReadyEvents
              rw [beq_eq_false_iff_ne.mpr hcntNeMax]
              by_cases hcz : (desc.count != 0#64) = true
              · simp only [hcz, Bool.false_eq_true, ↓reduceIte,
                  show ((EPOLLIN ||| (if decide (desc.count.toNat < 0xfffffffffffffffe) = true then EPOLLOUT else 0#32) ||| 0#32) &&&
                      (EPOLLIN ||| EPOLLERR ||| EPOLLHUP)) = EPOLLIN by
                    cases decide (desc.count.toNat < 0xfffffffffffffffe) <;> decide +kernel,
                  show (EPOLLIN != 0#32) = true from rfl]
              · simp only [hcz, Bool.false_eq_true, ↓reduceIte,
                  show ((0#32 ||| (if decide (desc.count.toNat < 0xfffffffffffffffe) = true then EPOLLOUT else 0#32) ||| 0#32) &&&
                      (EPOLLIN ||| EPOLLERR ||| EPOLLHUP)) = 0#32 by
                    cases decide (desc.count.toNat < 0xfffffffffffffffe) <;> decide +kernel,
                  bne_self_eq_false]
          change perm.Perm (epollReadyEventfdEvents s.os.fs
            { interest := [(efd, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := d })] }) at hperm
          rw [hready] at hperm
          by_cases hcz : (desc.count != 0#64) = true
          · simp only [hcz, ↓reduceIte] at hperm
            have heq := List.Perm.eq_singleton hperm
            subst heq
            right
            have : (rb.x2.truncate 32).toNat = ((rb.x2.truncate 32).toNat - 1) + 1 := by omega
            rw [this]; simp [List.take]
          · simp only [hcz, Bool.false_eq_true, ↓reduceIte] at hperm
            have heq := (List.Perm.nil_eq hperm.symm).symm
            subst heq
            exact Or.inl List.take_nil
        exact deliverOne _ hcases (fun _ => hnonneg) hdel
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hsRaw
        by_cases htPos : (!(rb.x3.truncate 32).slt 0#32) = true
        · simp only [htPos, ↓reduceIte] at hsRaw
          have hnonneg : (rb.x3.truncate 32).slt 0#32 = false := by simpa using htPos
          rcases hsRaw with hEintr | ⟨outEvents, _, hbatch, hdel⟩
          · exact ⟨-EINTR, s.mem, s.os, fPre, hEintr, hva, (fun _ _ => rfl),
              sharedLinuxOnly_op hshFds ⟨rfl, rfl, rfl⟩, codeMem_op_none hcFds rfl,
              ⟨bufBs, Or.inl ⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, fun _ h => h⟩
          · exact deliverOne outEvents
              (validEpollBatch_singleton_eventfd_epollin hefdFs hefdKind hcntNeMax hbatch)
              (fun _ => hnonneg) hdel
        · simp only [htPos, Bool.false_eq_true, ↓reduceIte] at hsRaw
          rcases hsRaw with hEintr | ⟨outEvents, hge1, _, hbatch, hdel⟩
          · exact ⟨-EINTR, s.mem, s.os, fPre, hEintr, hva, (fun _ _ => rfl),
              sharedLinuxOnly_op hshFds ⟨rfl, rfl, rfl⟩, codeMem_op_none hcFds rfl,
              ⟨bufBs, Or.inl ⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, fun _ h => h⟩
          · have hcases := validEpollBatch_singleton_eventfd_epollin hefdFs hefdKind hcntNeMax hbatch
            exact deliverOne outEvents hcases (fun hnil => by subst hnil; simp at hge1) hdel)
  refine (entails_of_eq (Q := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
    exclMonAt tid r ∗ ownMtFrag (atTid mainTid (AtomSep.ofLinux fPre)))) (by rw [← hpreEq])).trans ?_
  refine hbase.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_mono .rfl (sep_mono .rfl (exists_elim fun ret => exists_elim fun fPost =>
    mtU_sep_pure_elim_l fun ⟨bufBs', hcond, hfPost⟩ => ?_))
  subst hfPost
  have hex1 :
      iprop(regsOwnAt (Extra := Extra) tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (AtomSep.ofLinux
              (fFds • LinuxMemFrag.fragPtsTo rb.x1 (.own 1) bufBs')))) ⊢
      iprop(∃ bufBs0 : List (BitVec 8),
            ⌜(ret = -EINTR ∧ bufBs0 = bufBs) ∨
             (ret = 0#64 ∧ (rb.x3.truncate 32).slt 0#32 = false ∧ bufBs0 = bufBs) ∨
             (ret = 1#64 ∧ bufBs0.length = 16 ∧
              word32OfBytesLE bufBs0 0 = EPOLLIN ∧ word64OfBytesLE bufBs0 8 = d)⌝ ∗
            regsOwnAt tid { rb with x0 := ret } ∗
            mtFdOwn epfd dqEp epEntry ∗ mtFdOwn efd dqEfd efdEntry ∗
            ownMtFrag (atTid mainTid (fragPtsTo rb.x1 (.own 1) bufBs0))) := by
    refine exists_intro_trans bufBs' (mtU_sep_pure_intro_l hcond ?_)
    simp only [mtFdOwn, fFds, ← ownMtFrag_op, ← atTid_op, AtomSep.ofLinux_op,
      AtomSep.ofLinux_fragFdOwn, AtomSep.ofLinux_fragPtsTo]
    rw [← ORA.assoc]
  exact exists_intro_trans ret hex1

end ProofLib.Arm64.Concurrent.Lib
