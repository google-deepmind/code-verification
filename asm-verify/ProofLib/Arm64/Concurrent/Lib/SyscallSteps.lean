/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.LinuxMemHelpers
import Iris.Algebra.CMRA
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Unified AArch64 Threading Syscall Step Rules (`ProofLib.Arm64.Concurrent.Lib.SyscallSteps`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Single-step and CPS weakest-precondition rules directly over bare
  `MtWpUnified.wpOneStepModeStop` / `wpModeStop` / `wpStop` (with `erasedTrace` and native Slot-13
  `ExclMonUR` / `exclMonAt`) for Linux AArch64 threading syscalls:
  1. `mtStep_svc_inv`: inversion of `MtStep` on an awake thread fetching `SVC #0`.
  2. `wpOneStep_futex_wait`, `wpStop_futex_wait_inv_lc`, `wpOneStep_futex_wait_bitset_mask`,
     `wpStop_futex_wait_bitset_mask_inv_lc`, `wpOneStep_futex_wait_bitset`,
     `wpStop_futex_wait_bitset_inv_lc`: `FUTEX_WAIT[_PRIVATE]` and
     `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional `FUTEX_CLOCK_REALTIME`, null timeout, and
     arbitrary non-zero 32-bit bitset mask), handling both `-EAGAIN` mismatch and
     blocking/wakeup.
  3. `wpOneStep_futex_wake_private`, `wpOneStep_futex_wake_bitset_private`,
     `wpOneStep_futex_wake_op_private`, `wpOneStep_futex_requeue_private`,
     `wpOneStep_futex_cmp_requeue_private`, `wpStop_futex_cmp_requeue_private_inv_lc`:
     `FUTEX_WAKE_PRIVATE`, `FUTEX_WAKE_BITSET_PRIVATE` (non-zero bitset mask),
     `FUTEX_WAKE_OP_PRIVATE` (atomic 32-bit op on `uaddr2` with disjoint dual-address wakeup),
     and `FUTEX_REQUEUE_PRIVATE` / `FUTEX_CMP_REQUEUE_PRIVATE` (waking and requeuing blocked
     waiters from `uaddr` to `uaddr2`), transferring woken waiters' registers from
     `blockedRegsPoolU` to `wokenRegsPoolU`.
  4. `wpOneStep_exit_thread`, `wpModeStop_exit_thread`, `wpStop_exit_thread`: non-main `SYS_exit`.
  5. `wpModeStop_exit_group`, `wpModeStop_exit_group_multi`, `wpModeStop_exit_group_single`,
     `wpStop_exit_group_multi`, `wpStop_exit_group_single`: `SYS_exit_group` lifted from
     `MtWpUnified.wpStepMode_exit_group_gen` with optional spawn-mode witness.
  6. `wpModeStop_clone_first`, `wpStop_clone_first`, `wpModeStop_clone_next`,
     `wpStop_clone_next`, `wpModeStop_clone_any`, `wpStop_clone_any`: first-worker, subsequent,
     and arbitrary-count `SYS_clone` rules lifted from `MtWpUnified.wpStepModeStop_clone_*_excl`,
     delivering `exclMonAt childTid none` to each spawned child.
  7. `atTid_fragStdin_eq`, `wpOneStep_read_stdin`, `wpModeStop_read_stdin`, `wpStop_read_stdin`:
     `SYS_read` on `stdin` (`fd = 0`) into an exclusively owned writable buffer `fragPtsTo`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AsmCore.Process
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs MachineFrag MachineRelProp UserVaMapped
  LinuxMemFrag LinuxMemRel arm64VaSlotConfig stdioStdinFd
  linuxMemRel_mono_left linuxMemRel_mono_right linuxMemRel_stdin_full
  linuxMemRel_ptsTo_len_le linuxMemRel_ptsTo_canWrite_full
  linuxMemRel_upd_ptsTo_writeBytes linuxMemRel_upd_stdin_pos
  ExclOptRel exclOptRel_op_some_frame_none
  fragRegs fragCodeAt fragPtsTo fragStdin fragStdout fragStderr fragFsEntries
  fragSigAltStack fragSigMask fragSigPending toLinux_fragRegs)
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI Iris.View

/-! ## 1. `SVC #0` Inversion and `setThread` State-Update Helpers -/

/-- Invert `MtStep` for an awake thread whose current `pc` fetches `SVC #0`. -/
theorem mtStep_svc_inv {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState}
    (hts : ms.threads tid = some ts)
    (haw : ts.futexWait = none)
    (hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.system false 0#16))
    (hmt : MtStep prog ms tid ms')
    (hmov : ts.sve.pendingMovprfx = none)
    (hno_sig : ∀ sig, isDeliverableSig ms ts sig = false := by intro _; rfl)
    (hdep : ts.sigTrampolineDepth = 0 := by rfl) :
    MtSvcStep prog ms tid ts ms' := by
  cases hmt with
  | exec _ h_tid _ _ h_f h_ns _ =>
    rw [hts] at h_tid; cases h_tid; rw [hfetch] at h_f; cases h_f; exact absurd rfl h_ns
  | exec_svc _ h_tid _ _ _ _ h_svc =>
    rw [hts] at h_tid; cases h_tid; exact h_svc
  | exec_svc_movprfx _ h_tid _ _ _ h_mp =>
    rw [hts] at h_tid; cases h_tid; rw [hmov] at h_mp; cases h_mp
  | halt_unmapped _ h_tid _ _ _ h_f =>
    rw [hts] at h_tid; cases h_tid; rw [hfetch] at h_f; cases h_f
  | deliver_sig _ _ h_tid _ _ _ hsig _ =>
    rw [hts] at h_tid; cases h_tid; rw [hno_sig _] at hsig; cases hsig
  | exec_rt_sigreturn_trampoline _ _ h_tid _ _ hd _ _ =>
    rw [hts] at h_tid; cases h_tid; omega
  | futex_signal_wake _ _ h_tid _ h_w _ _ =>
    rw [hts] at h_tid; cases h_tid; rw [haw] at h_w; cases h_w
  | futex_spurious_wake _ h_tid _ h_w _ =>
    rw [hts] at h_tid; cases h_tid; rw [haw] at h_w; cases h_w
  | futex_deadlock_stutter _ h_tid _ h_w _ _ =>
    rw [hts] at h_tid; cases h_tid; rw [haw] at h_w; cases h_w

private theorem mtStep_running_pre {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (hmt : MtStep prog ms tid ms') :
    ms.shared.groupExit = none ∧ ∃ ts, ms.threads tid = some ts ∧ ts.status = .Running := by
  cases hmt with
  | exec hp ht hr _ _ _ _ | exec_svc hp ht hr _ _ _ _ | exec_svc_movprfx hp ht hr _ _ _
  | halt_unmapped hp ht hr _ _ _ | deliver_sig _ hp ht hr _ _ _ _
  | exec_rt_sigreturn_trampoline _ hp ht hr _ _ _ _ | futex_signal_wake _ hp ht hr _ _ _
  | futex_spurious_wake hp ht hr _ _ | futex_deadlock_stutter hp ht hr _ _ _ =>
    exact ⟨hp, _, ht, hr⟩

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

private theorem machineRegsOfThread_congr {ts ts' : ThreadState}
    (hregs : ts'.regs = ts.regs) (hvregs : ts'.vregs = ts.vregs) (hsp : ts'.sp = ts.sp)
    (hpstate : ts'.pstate = ts.pstate) (hfpsr : ts'.fpsr = ts.fpsr) :
    machineRegsOfThread ts' = machineRegsOfThread ts := by
  simp only [machineRegsOfThread, MachineRegs.ofState, MtState.toThreadSingle,
    hregs, hvregs, hsp, hpstate, hfpsr]

private theorem machineRegsOfThread_write_x0 {ts ts' : ThreadState} {v : BitVec 64}
    (hregs : ts'.regs = ts.regs.write 0#5 v) (hvregs : ts'.vregs = ts.vregs)
    (hsp : ts'.sp = ts.sp) (hpstate : ts'.pstate = ts.pstate) (hfpsr : ts'.fpsr = ts.fpsr) :
    machineRegsOfThread ts' = { machineRegsOfThread ts with x0 := v } := by
  have hw := MachineRegs.ofState_writeReg64 ((default : MtState).toThreadSingle ts) Reg.x0 v
  have h1 : machineRegsOfThread ts' =
      MachineRegs.ofState (((default : MtState).toThreadSingle ts).writeReg64 Reg.x0 v) := by
    simp only [machineRegsOfThread, MachineRegs.ofState, MtState.toThreadSingle,
      CpuState.writeReg64, hregs, hvregs, hsp, hpstate, hfpsr]
    rfl
  exact h1.trans hw

private theorem mtIsMultiThreaded_of_nextTid {ms ms' : GhostMtState}
    (h : ms'.nextTid = ms.nextTid) : mtIsMultiThreaded ms' = mtIsMultiThreaded ms := by
  simp only [mtIsMultiThreaded, h]

private theorem toLinuxOsState_setThread {ms : GhostMtState} {t os : Tid} {ts ts' : ThreadState}
    (hl : ms.lthreads t = some (os, ts))
    (hc : GhostMtState.Coupled ms) (hrun : ts.status = .Running)
    (hsas : ts'.sigAltStack = ts.sigAltStack)
    (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending) :
    (ms.setThread t ts').toLinuxOsState = ms.toLinuxOsState := by
  have hos_eq : (ms.osTid t).getD t = os := by simp [GhostMtState.osTid, hl]
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 t os ts hl hrun).2.2
  unfold GhostMtState.toLinuxOsState GhostMtState.setThread MtState.toLinuxOsState MtState.setThread
  simp only [hos_eq]
  by_cases h : mainTid = os
  · subst h; simp [hos_ms, hsas, hsm, hsp]
  · simp [h]

private theorem mtSigStateInv_setThread {ms : GhostMtState} {t : Tid} {ts ts' : ThreadState}
    (hts : ms.threads t = some ts) (hsig : MtSigStateInv ms)
    (hsm : ts'.sigMask = ts.sigMask) (hsp : ts'.sigPending = ts.sigPending) :
    MtSigStateInv (ms.setThread t ts') := by
  refine ⟨hsig.1, fun t' ts0 ht' => ?_⟩
  rw [GhostMtState.threads_setThread] at ht'
  by_cases heq : t' = t
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht'
    subst ht'; rw [hsm, hsp]; exact hsig.2 t' ts hts
  · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht'
    exact hsig.2 t' ts0 ht'

private theorem toLinuxOsState_applyThreadSingle_os_eq {ms : GhostMtState} {tid os : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hl : ms.lthreads tid = some (os, ts))
    (hc : GhostMtState.Coupled ms) (hrun : ts.status = .Running)
    (hsas : s'.os.sigAltStack = ts.sigAltStack)
    (hsm : s'.os.sigMask = ts.sigMask)
    (hsp : s'.os.sigPending = ts.sigPending) :
    (ms.applyThreadSingle tid ts s' newMon invOthers).toLinuxOsState =
      { s'.os with
        sigAltStack := ((ms.ms.threads mainTid).getD {}).sigAltStack
        sigMask := ((ms.ms.threads mainTid).getD {}).sigMask
        sigPending := ((ms.ms.threads mainTid).getD {}).sigPending } := by
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  unfold GhostMtState.toLinuxOsState GhostMtState.applyThreadSingle
  simp only [hos_eq]
  unfold MtState.toLinuxOsState AsmCore.Process.toLinuxOsState SharedLinuxState.toLinuxOsState
    MtState.applyThreadSingle SharedLinuxState.updateFromLinuxOs
  have hmain :
      (((if invOthers = true then
          MtState.invalidateOtherMonitors
            (fun t => if (t == os) = true then some {
              regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
              tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
              dit := s'.dit, exclFails := s'.exclFails,
              sve := s'.sve, exclMon := newMon, status := s'.status,
              sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask,
              sigPending := s'.os.sigPending, clearChildTid := ts.clearChildTid, futexWait := none,
              sigTrampolineDepth := ts.sigTrampolineDepth }
            else ms.ms.threads t) os ms.ms.shared.mem s'.mem
        else
          fun t => if (t == os) = true then some {
            regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
            tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
            dit := s'.dit, exclFails := s'.exclFails,
            sve := s'.sve, exclMon := newMon, status := s'.status,
            sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask,
            sigPending := s'.os.sigPending, clearChildTid := ts.clearChildTid, futexWait := none,
            sigTrampolineDepth := ts.sigTrampolineDepth }
          else ms.ms.threads t) mainTid).getD {}) =
        let m0 := (ms.ms.threads mainTid).getD {}
        { ((if invOthers = true then
            MtState.invalidateOtherMonitors
              (fun t => if (t == os) = true then some {
                regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
                tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
                dit := s'.dit, exclFails := s'.exclFails,
                sve := s'.sve, exclMon := newMon, status := s'.status,
                sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask,
                sigPending := s'.os.sigPending, clearChildTid := ts.clearChildTid, futexWait := none,
                sigTrampolineDepth := ts.sigTrampolineDepth }
              else ms.ms.threads t) os ms.ms.shared.mem s'.mem
          else
            fun t => if (t == os) = true then some {
              regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
              tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
              dit := s'.dit, exclFails := s'.exclFails,
              sve := s'.sve, exclMon := newMon, status := s'.status,
              sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask,
              sigPending := s'.os.sigPending, clearChildTid := ts.clearChildTid, futexWait := none,
              sigTrampolineDepth := ts.sigTrampolineDepth }
            else ms.ms.threads t) mainTid).getD {} with
          sigAltStack := m0.sigAltStack, sigMask := m0.sigMask, sigPending := m0.sigPending } := by
    by_cases hmt : mainTid = os
    · subst hmt
      cases invOthers <;>
        simp [MtState.invalidateOtherMonitors, hos_ms, hsas, hsm, hsp]
    · cases invOthers with
      | false => simp [hmt]
      | true =>
        simp only [↓reduceIte, MtState.invalidateOtherMonitors, beq_eq_false_iff_ne.mpr hmt,
          Bool.false_eq_true]
        cases hm : ms.ms.threads mainTid <;> simp [ThreadState.invalidateExclMonIfChanged]
  dsimp only
  have h1 := congrArg ThreadState.sigAltStack hmain
  have h2 := congrArg ThreadState.sigMask hmain
  have h3 := congrArg ThreadState.sigPending hmain
  dsimp only at h1 h2 h3
  rw [show (default : ThreadState) = {} from rfl, h1, h2, h3]

private theorem mtSigStateInv_applyThreadSingle_sigEq {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hsig : MtSigStateInv ms)
    (hrl : s'.os.rlimits = ms.shared.rlimits)
    (hsm : s'.os.sigMask = ts.sigMask)
    (hsp : s'.os.sigPending = ts.sigPending) :
    MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  refine ⟨?_, fun t ts' hts' => ?_⟩
  · change s'.os.rlimits = {}; rw [hrl]; exact hsig.1
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'
      simp only [hsm, hsp]; exact hsig.2 t ts hts
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hsig.2 t ts' hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        obtain ⟨ts0, hts0, rfl⟩ := hts'
        exact hsig.2 t ts0 hts0

private theorem mtDitRel_setThread {ms : GhostMtState} {t : Tid} {ts ts' : ThreadState}
    {m : MtMachineFrag} (hts : ms.threads t = some ts) (hdit : ts'.dit = ts.dit)
    (h : MtDitRel ms m) : MtDitRel (ms.setThread t ts') m :=
  mtDitRel_of_threads_dit_eq h fun t' ts0 ht' => by
    by_cases heq : t' = t
    · subst heq; rw [hts] at ht'; cases ht'
      exact ⟨ts', by simp [GhostMtState.threads_setThread], hdit⟩
    · exact ⟨ts0, by simp [GhostMtState.threads_setThread, heq, ht'], rfl⟩

private theorem mtStateAuth_update_setThread_same_regs {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {t os : Tid} {ts ts' : ThreadState}
    (hl : ms.lthreads t = some (os, ts))
    (hc : GhostMtState.Coupled ms) (hrun : ts.status = .Running)
    (hregs : machineRegsOfThread ts' = machineRegsOfThread ts)
    (htpidr : ts'.tpidrEl0 = ts.tpidrEl0) (hdit : ts'.dit = ts.dit)
    (hexcl : ts'.exclFails.length ≤ ts.exclFails.length)
    (hsas : ts'.sigAltStack = ts.sigAltStack) (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending)
    (hmov : ts'.sve.pendingMovprfx = none)
    (hmon : ts'.exclMon = none ∨ ts'.exclMon = ts.exclMon := by exact Or.inl rfl)
    (hfpcr : ts'.fpcr = ts.fpcr := by rfl) :
    ownMtStateAuth (Extra := Extra) ms ⊢ |==> ownMtStateAuth (ms.setThread t ts') := by
  have hts : ms.threads t = some ts := GhostMtState.threads_of_lthreads hl
  refine pure_elim _ (ownMtStateAuth_valid (Extra := Extra) ms) fun hv => ?_
  have hupd := ownMtStateAuth_update_alloc (Extra := Extra) (ms := ms)
    (ms' := ms.setThread t ts') (f' := {}) hv.1
    (mtSigStateInv_setThread hts hv.2 hsm hsp)
    (fun ff _ _ hmr => by
      rw [← MtMachineFrag.unit_eq, UORA.unit_left_id]
      refine ⟨fun t' hne => ?_, hmr.2.1, ?_⟩
      · obtain ⟨ts0, hts0, hc0⟩ := hmr.1 t' hne
        by_cases heq : t' = t
        · subst heq; rw [hts] at hts0; cases hts0
          refine ⟨ts', by simp [GhostMtState.threads_setThread], ?_⟩
          refine ⟨hregs ▸ hc0.1, htpidr ▸ hc0.2.1,
            fun k hk => Nat.le_trans hexcl (hc0.2.2.1 k hk),
            hsas ▸ hc0.2.2.2.1, hsm ▸ hc0.2.2.2.2.1, hsp ▸ hc0.2.2.2.2.2.1, hc0.2.2.2.2.2.2⟩
        · exact ⟨ts0, by simp [GhostMtState.threads_setThread, heq, hts0], hc0⟩
      · rw [toLinuxOsState_setThread hl hc hrun hsas hsm hsp]; exact hmr.2.2)
    mtTpidrDiscardOnly_unit
    (fun ff hd => by
      rw [← MtMachineFrag.unit_eq, UORA.unit_left_id]
      exact mtDitRel_setThread hts hdit hd)
    (hfpcr' := fun h => mtFpcrInv_setThread h (hfpcr.trans (h t ts hts)))
    (hmov' := fun h => mtMovprfxInv_setThread h hmov)
    (hhw' := fun ff _ hhw => by
      rw [← MtMachineFrag.unit_eq, UORA.unit_left_id]
      exact mtHwMonRel_conc_of_shared_eq (ms := ms) (ms' := ms.setThread t ts')
        rfl rfl (exclMonPreserved_setThread hts hmon) hhw)
  exact hupd.trans (bupd_mono sep_elim_left)

private theorem mtStateAuth_update_setThread_regs {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {t os : Tid} {ts ts' : ThreadState} {rb rb' : MachineRegs}
    (hl : ms.lthreads t = some (os, ts))
    (hc : GhostMtState.Coupled ms) (hrun : ts.status = .Running)
    (hregs : machineRegsOfThread ts' = rb')
    (htpidr : ts'.tpidrEl0 = ts.tpidrEl0) (hdit : ts'.dit = ts.dit)
    (hexcl : ts'.exclFails.length ≤ ts.exclFails.length)
    (hsas : ts'.sigAltStack = ts.sigAltStack) (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending)
    (hmov : ts'.sve.pendingMovprfx = none)
    (hmon : ts'.exclMon = none ∨ ts'.exclMon = ts.exclMon := by exact Or.inl rfl)
    (hfpcr : ts'.fpcr = ts.fpcr := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid t (fragRegs rb))) ⊢
      |==> iprop(ownMtStateAuth (ms.setThread t ts') ∗ ownMtFrag (atTid t (fragRegs rb'))) := by
  have hts : ms.threads t = some ts := GhostMtState.threads_of_lthreads hl
  refine pure_elim _ (sep_elim_left.trans (ownMtStateAuth_valid (Extra := Extra) ms)) fun hv => ?_
  have hlin_eq : toLinuxShared (fragRegs rb') = toLinuxShared (fragRegs rb) := by
    simp [toLinuxShared, toLinux_fragRegs]
  have hrx_eq : (fragRegs rb').rxStage = (fragRegs rb).rxStage := rfl
  refine ownMtStateAuth_frag_update hv.1 (mtSigStateInv_setThread hts hv.2 hsm hsp)
    (fun ff _ _ hmr => ?_) (fun _ t' => ?_) (fun ff hd => ?_) (fun _ t' => ?_)
    (hfpcr' := fun h => mtFpcrInv_setThread h (hfpcr.trans (h t ts hts)))
    (hmov' := fun h => mtMovprfxInv_setThread h hmov)
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms.setThread t ts')
        (f := atTid t (fragRegs rb)) (f' := atTid t (fragRegs rb'))
        (fun t' => by simp only [atTid, toThreadCpu]; split <;> rfl)
        (fun t' => by simp only [atTid, toThreadCpu]; split <;> rfl)
        rfl rfl rfl rfl (exclMonPreserved_setThread hts hmon) hhw)
  · refine ⟨fun t' hne => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases heq : t' = t
      · subst heq
        have hne_old : ((atTid t' (fragRegs rb) • ff).threads t') ≠ {} := by
          intro h0
          have hr0 := congrArg ThreadCpuFrag.regs h0
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_regs, toThreadCpu] at hr0
          change Iris.ORA.op (some (Iris.Excl.excl (DiscreteVal.mk rb))) (ff.threads t').regs = none
            at hr0
          exact (exclOptRel_op_some_frame_none (P := fun _ => False) (v := rb)
            (by rw [hr0]; trivial)).2
        obtain ⟨ts0, hts0, hc0⟩ := hmr.1 t' hne_old
        rw [hts] at hts0; cases hts0
        refine ⟨ts', by simp [GhostMtState.threads_setThread], ?_⟩
        simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte] at hc0 ⊢
        have hfr : (ff.threads t').regs = none :=
          (exclOptRel_op_some_frame_none (v := rb) hc0.1).1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change ExclOptRel (fun r => machineRegsOfThread ts' = r)
            (Iris.ORA.op (some (Iris.Excl.excl (DiscreteVal.mk rb'))) (ff.threads t').regs)
          rw [hfr]; exact hregs
        · rw [htpidr]; exact hc0.2.1
        · intro k hk; exact Nat.le_trans hexcl (hc0.2.2.1 k hk)
        · rw [hsas]; exact hc0.2.2.2.1
        · rw [hsm]; exact hc0.2.2.2.2.1
        · rw [hsp]; exact hc0.2.2.2.2.2.1
        · exact hc0.2.2.2.2.2.2
      · have hsame : (atTid t (fragRegs rb') • ff).threads t' =
            (atTid t (fragRegs rb) • ff).threads t' := by
          simp [atTid, heq]
        rw [hsame] at hne ⊢
        obtain ⟨ts0, hts0, hc0⟩ := hmr.1 t' hne
        exact ⟨ts0, by simp [GhostMtState.threads_setThread, heq, hts0], hc0⟩
    · simpa only [MtMachineFrag.op_linux, atTid, hlin_eq] using hmr.2.1
    · rw [toLinuxOsState_setThread hl hc hrun hsas hsm hsp]
      simpa only [GhostMtState.setThread, GhostMtState.shared, MtState.setThread,
        MtMachineFrag.op_linux, atTid, hlin_eq] using hmr.2.2.1
    · refine ⟨fun a ag h => hmr.2.2.2.1.1 a ag ?_, fun a r h => hmr.2.2.2.1.2 a r ?_⟩
      · simpa only [MtMachineFrag.op_linux, atTid, hlin_eq] using h
      · simpa only [MtMachineFrag.op_rxStage, atTid, hrx_eq] using h
    · exact hmr.2.2.2.2.1
    · exact hmr.2.2.2.2.2
  · simp only [atTid, toThreadCpu]
    split <;> exact tpidrDiscardOnly_none
  · have hd' : MtDitRel ms (atTid t (fragRegs rb') • ff) := by
      intro t' hne
      have hdeq : ((atTid t (fragRegs rb') • ff).threads t').dit =
          ((atTid t (fragRegs rb) • ff).threads t').dit := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_dit, atTid, toThreadCpu]
        split <;> rfl
      rw [hdeq] at hne ⊢; exact hd t' hne
    exact mtDitRel_setThread hts hdit hd'
  · simp only [atTid, toThreadCpu]
    split <;> exact exclMonUnknownOnly_none

private theorem mtStateWfU_setThread_running {ms : GhostMtState} {tid os : Tid} {ts ts' : ThreadState}
    (hwf : MtStateWfU ms) (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hrun' : ts'.status = .Running) (hcct : ts'.clearChildTid = ts.clearChildTid)
    (hdep : ts'.sigTrampolineDepth = ts.sigTrampolineDepth := by rfl) :
    MtStateWfU (ms.setThread tid ts') := by
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have ⟨hlo, hlt⟩ := mtStateWfU_tid_bounds hwf hts
  have hne0 : (0 : Tid) ≠ tid := Nat.ne_of_lt hlo
  refine ⟨hwf.1, by simp [GhostMtState.threads_setThread, hne0, hwf.2.1], fun t ht => ?_,
    fun t t0 ht0 hnr => ?_, fun t t0 hnm ht0 => ?_, hwf.2.2.2.2.2.1, fun hge => ?_,
    GhostMtState.coupled_setThread (mtStateWfU_coupled hwf) hl hrun,
    fun t t0 ht0 => ?_,
    by simpa [GhostMtState.setThread, GhostMtState.shared, GhostMtState.osTid, hl, MtState.setThread] using mtStateWfU_sharedSigPending hwf,
    by simpa [GhostMtState.setThread, GhostMtState.shared, GhostMtState.osTid, hl, MtState.setThread] using mtStateWfU_monoNs hwf⟩
  · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    simp [GhostMtState.threads_setThread, hne, hwf.2.2.1 t ht]
  · rw [GhostMtState.threads_setThread] at ht0
    by_cases heq : t = tid
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact absurd hrun' hnr
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hwf.2.2.2.1 t t0 ht0 hnr
  · rw [GhostMtState.threads_setThread] at ht0
    by_cases heq : t = tid
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; rw [hcct]; exact hwf.2.2.2.2.1 t ts hnm hts
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hwf.2.2.2.2.1 t t0 hnm ht0
  · by_cases heq : mainTid = tid
    · exact ⟨ts', by simp [GhostMtState.threads_setThread, heq], hrun'⟩
    · obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.2.1 hge
      exact ⟨mts, by simp [GhostMtState.threads_setThread, heq, hmts], hmrun⟩
  · rw [GhostMtState.threads_setThread] at ht0
    by_cases heq : t = tid
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hdep.trans (mtStateWfU_sigTrampolineDepth hwf hts)
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht0
      exact mtStateWfU_sigTrampolineDepth hwf ht0

private theorem blockedRegsPoolU_insert_blocked {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState} {uaddr : BitVec 64}
    (hts : ms.threads tid = some ts) (haw : ts.futexWait = none)
    (hrun' : ts'.status = .Running) (hfw' : ts'.futexWait = some uaddr) :
    ∀ k, 1 ≤ tid → tid ≤ k →
      iprop(blockedRegsPoolU (Extra := Extra) ms k ∗
            ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts')))) ⊢
        blockedRegsPoolU (ms.setThread tid ts') k
  | 0, hlo, hhi => absurd (Nat.le_trans hlo hhi) (Nat.not_succ_le_zero 0)
  | k + 1, hlo, hhi => by
    rw [blockedRegsPoolU_succ, blockedRegsPoolU_succ]
    by_cases hk : tid = k + 1
    · subst hk
      have hpre : blockedRegsPoolU (Extra := Extra) (ms.setThread (k + 1) ts') k =
          blockedRegsPoolU ms k :=
        blockedRegsPoolU_congr fun t _ ht => by
          have hne : t ≠ k + 1 := by omega
          simp [blockedRegOfThreadU_eq, GhostMtState.threads_setThread, hne]
      have hnew : blockedRegOfThreadU (Extra := Extra) (ms.setThread (k + 1) ts') (k + 1) =
          ownMtFrag (atTid (k + 1) (fragRegs (machineRegsOfThread ts'))) := by
        have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
        simp [blockedRegOfThreadU_eq, GhostMtState.threads_setThread, hrun', hfw', hrr]
      have hold : blockedRegOfThreadU (Extra := Extra) ms (k + 1) = iprop(emp) := by
        simp [blockedRegOfThreadU_eq, hts, haw]
      rw [hpre, hnew, hold]
      exact sep_mono sep_elim_left .rfl
    · have hcur : blockedRegOfThreadU (Extra := Extra) (ms.setThread tid ts') (k + 1) =
          blockedRegOfThreadU ms (k + 1) := by
        simp [blockedRegOfThreadU_eq, GhostMtState.threads_setThread, Ne.symm hk]
      rw [hcur]
      refine (entails_of_eq (by ac_rfl)).trans
        (sep_mono (blockedRegsPoolU_insert_blocked hts haw hrun' hfw' k hlo
          (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hhi hk))) .rfl)

private theorem mtStateInterpStop_intro_running {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tr : List Arm64.Effect} {rem : Nat}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ownTraceChanAuth tr rem ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗
          ownExclMonAuth ms) ⊢
      MtStateInterpStop prog stop ms tr := by
  refine Entails.trans ?_ (mtStateInterpStop_intro hwf
    (Or.inl ((mtStateWfU_procStatus_running_iff hwf).mpr hge)))
  simp only [hge, Option.isNone_none, ↓reduceIte]
  exact sep_mono .rfl (sep_mono .rfl (sep_mono (exists_intro rem) .rfl))

private theorem wpModeStop_of_oneStep_tot {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : P ⊢ wpOneStepModeStop .tot prog stop (wpModeStop m prog stop) tid E pc
      (threadContOf .tot (wpModeStop m prog stop) tid E)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine h.trans (wpOneStepModeStop_tot_to_mode.trans
    ((wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_).trans wpModeStop_fold))
  cases m with
  | tot => exact .rfl
  | div => exact threadContOf_tot_to_div _ _ _ tn

/-! ## 2. `FUTEX_WAIT[_PRIVATE]` & `FUTEX_WAIT_BITSET[_PRIVATE]` -/

private theorem ownMtStateAuth_ptsTo32_canWrite_of_ne_discard {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 32}
    (hts : ms.threads tid = some ts) (hne : dq ≠ .discard) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq v) ⊢
      ⌜ms.shared.mem.canWrite addr 4 = true⌝ := by
  rw [ptsTo32_eq_atTid tid]
  refine (ownMtStateAuth_frag_agree ms _).trans (pure_mono fun ⟨_, _, hrel⟩ => ?_)
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hcell : ∀ (i : Nat), i < 4 →
      ms.shared.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw := by
    intro i hi
    let a := addr + BitVec.ofNat 64 i
    have hsub : (a - addr).toNat = i := by
      have ha : a - addr = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm addr, BitVec.add_sub_cancel]
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hidx : (a - addr).toNat < (leBytes32 v).length := by
      rw [hsub]; simp [leBytes32]; omega
    have hfrag : (fragPtsTo addr dq (leBytes32 v)).dataMem a =
        some (.inr (dq, Iris.toAgree (DiscreteVal.mk ((leBytes32 v)[(a - addr).toNat]'hidx)))) := by
      simp only [fragPtsTo, show (leBytes32 v).length ≤ 2 ^ 64 by simp [leBytes32], hidx,
        ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, _, _, _, _, hperm⟩ := hs.2.2.1 a _ hfrag
    cases dq with
    | discard => exact absurd rfl hne
    | own _ | ownDiscard _ => exact hperm
  have hall : ∀ (k : Nat) (off : Nat), off + k ≤ 4 →
      ms.shared.mem.allPerm (fun p => p.w && !p.x) (addr + BitVec.ofNat 64 off) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro off hle
      simp only [Mem.allPerm, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [hcell off (by omega)]; exact ⟨rfl, rfl⟩
      · have h1 : addr + BitVec.ofNat 64 off + 1#64 = addr + BitVec.ofNat 64 (off + 1) := by bv_omega
        rw [h1]; exact ih (off + 1) (by omega)
  simpa [Mem.canWrite] using hall 4 0 (by omega)

private theorem wpOneStep_futex_wait_core {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hwait : ((rb.x1.truncate 32 &&& 0xffffff7f#32) == FUTEX_WAIT ||
              ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = true)
    (hbitset : (((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = true →
               rb.x5.truncate 32 ≠ 0#32)
    (htimeout : rb.x3 = 0#64)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr dq curVal ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
            regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
           ⌜curVal = rb.x2.truncate 32 ∧ tn = .blocked pc rb⌝))) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ptsTo32 uaddr dq curVal))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_ptsTo32_read (Extra := Extra) (addr := uaddr) (dq := dq) (v := curVal) hts)
    fun hmem => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ptsTo32 uaddr dq curVal))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (match hprivOrRw with
     | Or.inl hp => pure_intro (Or.inl hp)
     | Or.inr hne => (ownMtStateAuth_ptsTo32_canWrite_of_ne_discard hts hne).trans (pure_mono Or.inr))
    fun hkey_or => ?_
  have hkey : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr
      ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) false = .ok () := by
    rcases hkey_or with hp | hcw
    · simp [futexKeyCheck, huaddr_align, huaddr_va, hp]
    · simp [futexKeyCheck, huaddr_align, huaddr_va, hcw]
  rcases hmem with ⟨hcanRead, hread32, _⟩
  have hallPerm : ms.shared.mem.allPerm (·.r) uaddr 4 = true := by
    simp only [Mem.canRead, Bool.and_eq_true] at hcanRead; exact hcanRead.1
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = uaddr :=
    (readReg64_of_regs_eq hrb Reg.x0).trans huaddr
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := readReg64_of_regs_eq hrb Reg.x1
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := readReg64_of_regs_eq hrb Reg.x2
  have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = 0#64 :=
    (readReg64_of_regs_eq hrb Reg.x3).trans htimeout
  have hx5 : (ms.toThreadSingle ts).readReg64 Reg.x5 = rb.x5 := readReg64_of_regs_eq hrb Reg.x5
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX :=
    (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  have hzeroBitset :
      ((((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) &&
        rb.x5.truncate 32 == 0#32) = false := by
    cases hb : (((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET)
    · rfl
    · simp [beq_eq_false_iff_ne.mpr (hbitset hb)]
  let waitBitset : BitVec 32 :=
    if ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET then
      rb.x5.truncate 32
    else FUTEX_BITSET_MATCH_ANY
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_valid (Extra := Extra) ms)
    fun ⟨_, hsig⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        if curVal != rb.x2.truncate 32 then
          ms'_raw = ms.ms.setThread os
            { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64,
                      exclMon := none, sve := sve' }
        else
          ms'_raw = ms.ms.setThread os
            { ts with futexWait := some uaddr, futexBitset := waitBitset,
                      futexPrivate := (rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32,
                      exclMon := none, sve := sve' } := by
    intro ms'_raw
    simp only [MtSvcStep, MtFutexStep, hthreads, hx8, hx0, hx1, hx2, hx3, hx5, hwait,
      hzeroBitset, waitBitset, hkey, hallPerm, hcanRead, hread32,
      show (SYS_FUTEX == SYS_CLONE) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT_GROUP) = false from by decide,
      show (SYS_FUTEX == SYS_GETTID) = false from by decide,
      show (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false from by decide,
      beq_self_eq_true, bne_self_eq_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw := by
    refine ⟨if curVal != rb.x2.truncate 32 then
        ms.ms.setThread os { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64,
                                     exclMon := none, sve := ts.sve }
      else
        ms.ms.setThread os { ts with futexWait := some uaddr, futexBitset := waitBitset,
                                     futexPrivate := (rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32,
                                     exclMon := none, sve := ts.sve },
      MtStep.exec_svc hge hos_ms hrun haw hfetch hmov ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, ?_⟩)⟩
    split <;> rfl
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨sve', _, hmov', hbr⟩ := (hsvc_iff ms'_raw).mp
    (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  have hrb_ts : machineRegsOfThread ts = rb :=
    (machineRegsOfThread_eq_toThreadSingle ms.ms ts).trans hrb
  have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
  by_cases hval : curVal = rb.x2.truncate 32
  · simp only [hval, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbr
    let ts' : ThreadState :=
      { ts with futexWait := some uaddr, futexBitset := waitBitset,
                futexPrivate := (rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32,
                exclMon := none, sve := sve' }
    have hms'_raw : ms'_raw = ms.ms.setThread os ts' := hbr
    subst hms'_raw
    have hms_eq : (ms.setThread tid ts').ms = ms.ms.setThread os ts' := by
      simp [GhostMtState.setThread, GhostMtState.osTid, hl]
    have hregs' : machineRegsOfThread ts' = rb :=
      (machineRegsOfThread_congr rfl rfl rfl rfl rfl).trans hrb_ts
    have hwf' : MtStateWfU (ms.setThread tid ts') :=
      mtStateWfU_setThread_running hwf hl hrun hrun rfl
    have ⟨hlo, hlt⟩ := mtStateWfU_tid_bounds hwf hts
    have htn : threadNextU (ms.setThread tid ts') tid = .blocked pc rb := by
      rw [threadNextU_eq, GhostMtState.threads_setThread]
      simp only [GhostMtState.setThread, GhostMtState.shared, MtState.setThread,
        hge, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, show ts'.status = .Running from hrun, hrr,
        show ts'.futexWait = some uaddr from rfl, show ts'.pc = pc from hpc, hregs']
    refine bupd_step (mtStateAuth_update_setThread_same_regs (Extra := Extra) (ts' := ts') hl hc hrun
        (hregs'.trans hrb_ts.symm) rfl rfl (Nat.le_refl _) rfl rfl rfl hmov')
      (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗
        erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
        blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
      (entails_of_eq (by ac_rfl)) ?_
    refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem
      (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
        regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
        ownExclMonAuth ms))
      (entails_of_eq (by ac_rfl)) fun rem' => ?_
    refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms.setThread tid ts')
        rfl (Nat.le_refl _) (exclMonPreserved_setThread (ts' := ts') hts (Or.inl rfl)))
      (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
        regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
        blockedRegsPoolU ms (ms.nextTid - 1)))
      (entails_of_eq (by ac_rfl)) ?_
    have hins := blockedRegsPoolU_insert_blocked (Extra := Extra) (ts' := ts') hts haw hrun rfl
      (ms.nextTid - 1) hlo (Nat.le_sub_one_of_lt hlt)
    rw [hregs', ← regsOwnAt_eq] at hins
    refine Entails.trans ?_ bupd_intro
    refine Entails.trans ?_ (exists_intro (ms.setThread tid ts'))
    refine mtU_sep_pure_intro_l ⟨hms_eq, ghostMtStepRel_setThread ms tid ts'⟩ ?_
    simp only [show ¬ ((ms.setThread tid ts').nextTid > ms.nextTid) from Nat.lt_irrefl _,
      ↓reduceIte, htn]
    have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
      (ms := ms.setThread tid ts') (tr := tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts'))
      (rem := rem') hwf' hge
    have hwk := wokenRegsPoolU_setThread (Extra := Extra) (ms := ms) (tid := tid) (ts' := ts')
    refine (entails_of_eq (Q := iprop(
        ((ownMtStateAuth (ms.setThread tid ts') ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
          (blockedRegsPoolU ms (ms.nextTid - 1) ∗ regsOwnAt tid rb) ∗
          ownExclMonAuth (ms.setThread tid ts')) ∗
         ptsTo32 uaddr dq curVal) ∗
        (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans
      (sep_elim_left.trans ?_)
    refine (sep_mono (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono hins .rfl)))) .rfl).trans ?_
    exact sep_mono hsi
      (sep_emp.mpr.trans (sep_mono
        (sep_emp.mpr.trans (sep_mono .rfl (or_intro_right_trans (pure_intro ⟨hval, trivial⟩))))
        (emp_sep.mpr.trans (sep_mono hwk .rfl))))
  · simp only [bne_iff_ne.mpr hval, ↓reduceIte] at hbr
    let ts' : ThreadState :=
      { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64,
                exclMon := none, sve := sve' }
    have hms'_raw : ms'_raw = ms.ms.setThread os ts' := hbr
    subst hms'_raw
    have hms_eq : (ms.setThread tid ts').ms = ms.ms.setThread os ts' := by
      simp [GhostMtState.setThread, GhostMtState.osTid, hl]
    have hregs' : machineRegsOfThread ts' = { rb with x0 := -Arm64.EAGAIN } := by
      rw [machineRegsOfThread_write_x0 (ts := ts) (ts' := ts') rfl rfl rfl rfl rfl, hrb_ts]
    have hwf' : MtStateWfU (ms.setThread tid ts') :=
      mtStateWfU_setThread_running hwf hl hrun hrun rfl
    have htn : threadNextU (ms.setThread tid ts') tid = .runnable (pc + 4#64) := by
      rw [threadNextU_eq, GhostMtState.threads_setThread]
      simp [GhostMtState.setThread, GhostMtState.shared, MtState.setThread, hge, ts', hrun, hpc, haw, hrr]
    rw [regsOwnAt_eq]
    refine bupd_step (mtStateAuth_update_setThread_regs (Extra := Extra) (ts' := ts')
        (rb := rb) (rb' := { rb with x0 := -Arm64.EAGAIN }) hl hc hrun hregs' rfl rfl
        (Nat.le_refl _) rfl rfl rfl hmov')
      (R := iprop(codeWord pc svc0WordU ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
        blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
      (entails_of_eq (by ac_rfl)) ?_
    rw [← regsOwnAt_eq]
    refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem
      (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
        regsOwnAt tid { rb with x0 := -Arm64.EAGAIN } ∗ ptsTo32 uaddr dq curVal ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
        ownExclMonAuth ms))
      (entails_of_eq (by ac_rfl)) fun rem' => ?_
    refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms.setThread tid ts')
        rfl (Nat.le_refl _) (exclMonPreserved_setThread (ts' := ts') hts (Or.inl rfl)))
      (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
        regsOwnAt tid { rb with x0 := -Arm64.EAGAIN } ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
        blockedRegsPoolU ms (ms.nextTid - 1)))
      (entails_of_eq (by ac_rfl)) ?_
    rw [← blockedRegsPoolU_setThread_awake (Extra := Extra) (ts' := ts') hts haw haw]
    refine Entails.trans ?_ bupd_intro
    refine Entails.trans ?_ (exists_intro (ms.setThread tid ts'))
    refine mtU_sep_pure_intro_l ⟨hms_eq, ghostMtStepRel_setThread ms tid ts'⟩ ?_
    simp only [show ¬ ((ms.setThread tid ts').nextTid > ms.nextTid) from Nat.lt_irrefl _,
      ↓reduceIte, htn]
    have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
      (ms := ms.setThread tid ts') (tr := tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts'))
      (rem := rem') hwf' hge
    have hwk := wokenRegsPoolU_setThread (Extra := Extra) (ms := ms) (tid := tid) (ts' := ts')
    refine (entails_of_eq (Q := iprop(
        ((ownMtStateAuth (ms.setThread tid ts') ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
          blockedRegsPoolU (ms.setThread tid ts') (ms.nextTid - 1) ∗
          ownExclMonAuth (ms.setThread tid ts')) ∗
         (ptsTo32 uaddr dq curVal ∗ regsOwnAt tid { rb with x0 := -Arm64.EAGAIN })) ∗
        (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans
      (sep_elim_left.trans ?_)
    exact sep_mono hsi
      (sep_emp.mpr.trans (sep_mono
        (sep_mono .rfl (or_intro_left_trans (mtU_sep_pure_intro_l ⟨hval, trivial⟩ .rfl)))
        (emp_sep.mpr.trans (sep_mono hwk .rfl))))

/-- Atomic single-step rule for `FUTEX_WAIT` and `FUTEX_WAIT_PRIVATE` with null timeout (`X3 = 0`).
    Returns `-EAGAIN` at `pc + 4` on word mismatch, or transitions to `.blocked pc rb` while
    depositing `regsOwnAt tid rb` into `blockedRegsPoolU`. -/
theorem wpOneStep_futex_wait {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
    (htimeout : rb.x3 = 0#64)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr dq curVal ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
            regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
           ⌜curVal = rb.x2.truncate 32 ∧ tn = .blocked pc rb⌝))) :=
  wpOneStep_futex_wait_core hthreads halign hnr
    (by simp [hop])
    (fun hb => by rw [hop] at hb; exact absurd hb (by decide))
    htimeout huaddr huaddr_align huaddr_va hprivOrRw

/-- Atomic single-step rule for `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional
    `FUTEX_CLOCK_REALTIME`, null timeout `X3 = 0`, and any non-zero 32-bit bitset mask
    `X5.truncate 32 ≠ 0#32`). Returns `-EAGAIN` at `pc + 4` on word mismatch, or transitions to
    `.blocked pc rb` while depositing `regsOwnAt tid rb` into `blockedRegsPoolU`. -/
theorem wpOneStep_futex_wait_bitset_mask {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET)
    (htimeout : rb.x3 = 0#64)
    (hval3 : rb.x5.truncate 32 ≠ 0#32)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr dq curVal ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
            regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
           ⌜curVal = rb.x2.truncate 32 ∧ tn = .blocked pc rb⌝))) :=
  wpOneStep_futex_wait_core hthreads halign hnr
    (by simp [hop])
    (fun _ => hval3)
    htimeout huaddr huaddr_align huaddr_va hprivOrRw

/-- Atomic single-step rule for `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional
    `FUTEX_CLOCK_REALTIME`, null timeout `X3 = 0`, and `X5.truncate 32 = FUTEX_BITSET_MATCH_ANY`).
    Returns `-EAGAIN` at `pc + 4` on word mismatch, or transitions to `.blocked pc rb` while
    depositing `regsOwnAt tid rb` into `blockedRegsPoolU`. -/
theorem wpOneStep_futex_wait_bitset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET)
    (htimeout : rb.x3 = 0#64)
    (hval3 : rb.x5.truncate 32 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr dq curVal ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
            regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
           ⌜curVal = rb.x2.truncate 32 ∧ tn = .blocked pc rb⌝))) :=
  wpOneStep_futex_wait_bitset_mask hthreads halign hnr hop htimeout
    (by rw [hval3]; decide) huaddr huaddr_align huaddr_va hprivOrRw

private theorem wpStop_futex_wait_inv_lc_core {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {rb : MachineRegs}
    {P I R : MtIPropFor Extra}
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗
          regsOwnAt tid rb ∗ erasedTrace ∗ R))
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hstep : ∀ v : BitVec 32,
      iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
            ptsTo32 uaddr dq v ∗ erasedTrace) ⊢
        wpOneStepModeStop .tot prog stop (wpStop prog stop) tid (E \ N) pc
          (fun tn => iprop(ptsTo32 uaddr dq v ∗
            ((⌜v ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
             ⌜v = rb.x2.truncate 32 ∧ tn = .blocked pc rb⌝))))
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ R) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_inv_lc hsub
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R)) hsplit ?_
  refine (sep_mono hopen .rfl).trans (sep_exists_right.mp.trans (exists_elim fun v => ?_))
  have hperm :
      iprop((ptsTo32 (Extra := Extra) uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)) ∗
        (codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R)) =
      iprop((codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
        ptsTo32 uaddr dq v ∗ erasedTrace) ∗ ((ptsTo32 uaddr dq v -∗ I) ∗ R)) := by ac_rfl
  refine wpOneStepModeStop_div_of_tot (hstep v)
    (R := iprop((ptsTo32 uaddr dq v -∗ I) ∗ R)) (entails_of_eq hperm) fun tn => ?_
  refine Entails.trans ?_ Iris.fupd_intro
  refine (entails_of_eq (Q := iprop(
      ((ptsTo32 uaddr dq v -∗ I) ∗ ptsTo32 uaddr dq v) ∗
      (((⌜v ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
        ⌜v = rb.x2.truncate 32 ∧ tn = .blocked pc rb⌝) ∗
       (£ 1 : MtIPropFor Extra) ∗ R))) (by ac_rfl)).trans
    ((sep_mono (wand_elim_left (P := ptsTo32 uaddr dq v) (Q := I)) .rfl).trans ?_)
  refine sep_mono .rfl (sep_or_right.mp.trans (or_elim ?_ ?_))
  · refine (entails_of_eq (Q := iprop(⌜v ≠ rb.x2.truncate 32 ∧ tn = .runnable (pc + 4#64)⌝ ∗
        ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := -Arm64.EAGAIN } ∗ R)))
      (by ac_rfl)).trans (mtU_sep_pure_elim_l fun ⟨_, htn⟩ => ?_)
    subst htn; rw [threadContOf_runnable]
    exact hcont (-Arm64.EAGAIN) (Or.inr rfl)
  · refine mtU_sep_pure_elim_l fun ⟨_, htn⟩ => ?_
    subst htn; rw [threadContOf_blocked_div]
    refine wand_intro ?_
    rw [← regsOwnAt_eq]
    exact (entails_of_eq (by ac_rfl)).trans (hcont 0#64 (Or.inl rfl))

/-- CPS helper for `FUTEX_WAIT[_PRIVATE]` opening invariant `inv N I` with one later credit `£ 1`,
    closing `I` immediately after the atomic check/block, and unifying the `-EAGAIN` and `0`
    wakeup continuations at `pc + 4` with a fresh `£ 1`. -/
theorem wpStop_futex_wait_inv_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {rb : MachineRegs}
    {P I R : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
    (htimeout : rb.x3 = 0#64)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗
          regsOwnAt tid rb ∗ erasedTrace ∗ R))
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ R) ⊢
        wpStop prog stop tid E (pc + 4#64))
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_futex_wait_inv_lc_core hsub hsplit hopen
    (fun v => wpOneStep_futex_wait (curVal := v) hthreads halign hnr hop htimeout huaddr huaddr_align huaddr_va hprivOrRw)
    hcont

/-- CPS helper for `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional `FUTEX_CLOCK_REALTIME`, null
    timeout `X3 = 0`, and any non-zero 32-bit bitset mask `X5.truncate 32 ≠ 0#32`) opening
    invariant `inv N I` with one later credit `£ 1`, closing `I` immediately after the atomic
    check/block, and unifying the `-EAGAIN` and `0` wakeup continuations at `pc + 4` with a
    fresh `£ 1`. -/
theorem wpStop_futex_wait_bitset_mask_inv_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {rb : MachineRegs}
    {P I R : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET)
    (htimeout : rb.x3 = 0#64)
    (hval3 : rb.x5.truncate 32 ≠ 0#32)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗
          regsOwnAt tid rb ∗ erasedTrace ∗ R))
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ R) ⊢
        wpStop prog stop tid E (pc + 4#64))
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_futex_wait_inv_lc_core hsub hsplit hopen
    (fun v => wpOneStep_futex_wait_bitset_mask (curVal := v) hthreads halign hnr hop htimeout hval3 huaddr huaddr_align huaddr_va hprivOrRw)
    hcont

/-- CPS helper for `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional `FUTEX_CLOCK_REALTIME`, null
    timeout `X3 = 0`, and `X5.truncate 32 = FUTEX_BITSET_MATCH_ANY`) opening invariant `inv N I`
    with one later credit `£ 1`, closing `I` immediately after the atomic check/block, and
    unifying the `-EAGAIN` and `0` wakeup continuations at `pc + 4` with a fresh `£ 1`. -/
theorem wpStop_futex_wait_bitset_inv_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr : BitVec 64}
    {dq : DFrac} {rb : MachineRegs}
    {P I R : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET)
    (htimeout : rb.x3 = 0#64)
    (hval3 : rb.x5.truncate 32 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗
          regsOwnAt tid rb ∗ erasedTrace ∗ R))
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ R) ⊢
        wpStop prog stop tid E (pc + 4#64))
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_futex_wait_bitset_mask_inv_lc hthreads halign hnr hop htimeout
    (by rw [hval3]; decide) huaddr huaddr_align huaddr_va hsub hsplit hopen hcont hprivOrRw

/-! ## 3. `FUTEX_WAKE_PRIVATE` -/

private def wakeThread (wts : ThreadState) (sve : SveState) : ThreadState :=
  { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64,
             futexWait := none, exclMon := none, sve := sve }

private def wakePrefix (ms : GhostMtState) (woken : List Tid) (wokenSves : Tid → SveState) :
    Nat → GhostMtState
  | 0 => ms
  | k + 1 =>
    let prev := wakePrefix ms woken wokenSves k
    match ms.lthreads (k + 1) with
    | some (o, wts) =>
      if wts.status == .Running && decide (o ∈ woken) then
        prev.setThread (k + 1) (wakeThread wts (wokenSves o))
      else prev
    | none => prev

private theorem wakePrefix_shared (ms : GhostMtState) (woken : List Tid) (wokenSves : Tid → SveState) :
    ∀ k, (wakePrefix ms woken wokenSves k).shared = ms.shared
  | 0 => rfl
  | k + 1 => by
    simp only [wakePrefix]
    cases ms.lthreads (k + 1) with
    | none => exact wakePrefix_shared ms woken wokenSves k
    | some p =>
      rcases p with ⟨o, wts⟩
      dsimp only
      split
      · simp [GhostMtState.setThread, GhostMtState.shared, MtState.setThread,
          wakePrefix_shared ms woken wokenSves k]
      · exact wakePrefix_shared ms woken wokenSves k

private theorem wakePrefix_nextTid (ms : GhostMtState) (woken : List Tid) (wokenSves : Tid → SveState) :
    ∀ k, (wakePrefix ms woken wokenSves k).nextTid = ms.nextTid
  | 0 => rfl
  | k + 1 => by
    simp only [wakePrefix]
    cases ms.lthreads (k + 1) with
    | none => exact wakePrefix_nextTid ms woken wokenSves k
    | some p =>
      rcases p with ⟨o, wts⟩
      dsimp only
      split
      · simp [GhostMtState.setThread, GhostMtState.nextTid,
          wakePrefix_nextTid ms woken wokenSves k]
      · exact wakePrefix_nextTid ms woken wokenSves k

private theorem wakePrefix_lthreads (ms : GhostMtState) (woken : List Tid) (wokenSves : Tid → SveState) :
    ∀ k t, (wakePrefix ms woken wokenSves k).lthreads t =
      if 1 ≤ t ∧ t ≤ k then
        match ms.lthreads t with
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some (o, wakeThread wts (wokenSves o))
          else some (o, wts)
        | none => none
      else ms.lthreads t
  | 0, t => by
    have hno : ¬ (1 ≤ t ∧ t ≤ 0) := fun ⟨h1, h0⟩ =>
      Nat.not_succ_le_zero 0 (Nat.le_trans h1 h0)
    simp only [hno, ↓reduceIte]; rfl
  | k + 1, t => by
    have ih := wakePrefix_lthreads ms woken wokenSves k t
    have ihk := wakePrefix_lthreads ms woken wokenSves k (k + 1)
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    simp only [hnotle, _root_.and_false, ↓reduceIte] at ihk
    have hle_iff : t ≠ k + 1 → (t ≤ k ↔ t ≤ k + 1) := fun ht =>
      ⟨Nat.le_succ_of_le, fun h => Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h ht)⟩
    simp only [wakePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none =>
      rw [ih]
      by_cases ht : t = k + 1
      · subst ht; simp [htk]
      · simp [hle_iff ht]
    | some p =>
      rcases p with ⟨o, wts⟩
      by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true
      · simp only [hcond, ↓reduceIte, GhostMtState.setThread]
        have hos_eq : ((wakePrefix ms woken wokenSves k).osTid (k + 1)).getD (k + 1) = o := by
          simp [GhostMtState.osTid, ihk, htk]
        rw [hos_eq]
        by_cases ht : t = k + 1
        · subst ht; simp [htk, hcond]
        · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ih, hle_iff ht]
      · have hf : (wts.status == .Running && decide (o ∈ woken)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
        by_cases ht : t = k + 1
        · subst ht; simp [htk, hf]
        · simp [hle_iff ht]

private theorem wakePrefix_threads (ms : GhostMtState) (woken : List Tid) (wokenSves : Tid → SveState) :
    ∀ k t, (wakePrefix ms woken wokenSves k).threads t =
      if 1 ≤ t ∧ t ≤ k then
        match ms.lthreads t with
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some (wakeThread wts (wokenSves o))
          else some wts
        | none => none
      else ms.threads t := by
  intro k t
  unfold GhostMtState.threads
  rw [wakePrefix_lthreads]
  split
  · cases ms.lthreads t with
    | none => rfl
    | some p =>
      rcases p with ⟨o, wts⟩
      by_cases hc : (wts.status == .Running && decide (o ∈ woken)) = true <;> simp [hc]
  · rfl

private theorem execStatus_eq_running_of_beq {s : ExecStatus} (h : (s == .Running) = true) :
    s = .Running := by
  cases s with
  | Running => rfl
  | Halted => cases h
  | Exited _ => cases h
  | Signaled _ => cases h
  | Panicked => cases h
  | OutOfMemory => cases h
  | Exception _ => cases h

open Classical in
private theorem wakePrefix_ms_threads {ms : GhostMtState} {woken : List Tid}
    {wokenSves : Tid → SveState} (hc : GhostMtState.Coupled ms) :
    ∀ k o, (wakePrefix ms woken wokenSves k).ms.threads o =
      if ∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
          wts.status = .Running ∧ o ∈ woken then
        (ms.ms.threads o).map (fun wts => wakeThread wts (wokenSves o))
      else ms.ms.threads o
  | 0, o => by
    have hno : ¬ ∃ lt, 1 ≤ lt ∧ lt ≤ 0 ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
        wts.status = .Running ∧ o ∈ woken := by
      rintro ⟨lt, h1, h0, _⟩; exact Nat.not_succ_le_zero 0 (Nat.le_trans h1 h0)
    simp only [hno, ↓reduceIte]; rfl
  | k + 1, o => by
    have ih := wakePrefix_ms_threads (woken := woken) (wokenSves := wokenSves) hc k o
    have ihk := wakePrefix_lthreads ms woken wokenSves k (k + 1)
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    simp only [hnotle, _root_.and_false, ↓reduceIte] at ihk
    simp only [wakePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none =>
      rw [ih]
      have hiff : (∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
            wts.status = .Running ∧ o ∈ woken) ↔
          (∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
            wts.status = .Running ∧ o ∈ woken) := by
        constructor
        · rintro ⟨lt, h1, hle, h⟩; exact ⟨lt, h1, Nat.le_succ_of_le hle, h⟩
        · rintro ⟨lt, h1, hle, wts, hlt, hr, hm⟩
          by_cases heq : lt = k + 1
          · subst heq; rw [htk] at hlt; cases hlt
          · exact ⟨lt, h1, Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq), wts, hlt, hr, hm⟩
      simp [hiff]
    | some p =>
      rcases p with ⟨o0, wts0⟩
      by_cases hcond : (wts0.status == .Running && decide (o0 ∈ woken)) = true
      · simp only [hcond, ↓reduceIte, GhostMtState.setThread, MtState.setThread]
        have hos_eq : ((wakePrefix ms woken wokenSves k).osTid (k + 1)).getD (k + 1) = o0 := by
          simp [GhostMtState.osTid, ihk, htk]
        rw [hos_eq]
        have hrun0 : wts0.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hmem0 : o0 ∈ woken := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
        by_cases ho : o = o0
        · subst ho
          have hms0 : ms.ms.threads o = some wts0 := (hc.2.1 (k + 1) o wts0 htk hrun0).2.2
          have hex : ∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
              wts.status = .Running ∧ o ∈ woken :=
            ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.le_refl _, wts0, htk, hrun0, hmem0⟩
          simp [hex, hms0]
        · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte, ih]
          have hiff : (∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
                wts.status = .Running ∧ o ∈ woken) ↔
              (∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
                wts.status = .Running ∧ o ∈ woken) := by
            constructor
            · rintro ⟨lt, h1, hle, h⟩; exact ⟨lt, h1, Nat.le_succ_of_le hle, h⟩
            · rintro ⟨lt, h1, hle, wts, hlt, hr, hm⟩
              by_cases heq : lt = k + 1
              · subst heq; rw [htk] at hlt; cases hlt; exact absurd rfl ho
              · exact ⟨lt, h1, Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq), wts, hlt, hr, hm⟩
          simp [hiff]
      · have hf : (wts0.status == .Running && decide (o0 ∈ woken)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
        have hiff : (∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
              wts.status = .Running ∧ o ∈ woken) ↔
            (∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ wts, ms.lthreads lt = some (o, wts) ∧
              wts.status = .Running ∧ o ∈ woken) := by
          constructor
          · rintro ⟨lt, h1, hle, h⟩; exact ⟨lt, h1, Nat.le_succ_of_le hle, h⟩
          · rintro ⟨lt, h1, hle, wts, hlt, hr, hm⟩
            by_cases heq : lt = k + 1
            · subst heq; rw [htk] at hlt; cases hlt
              have ht : (wts0.status == .Running && decide (o ∈ woken)) = true := by
                simp [hr, hm]; rfl
              exact absurd ht hcond
            · exact ⟨lt, h1, Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq), wts, hlt, hr, hm⟩
        simp [hiff]

private theorem wakePrefix_wf {ms : GhostMtState} {woken : List Tid} {wokenSves : Tid → SveState}
    (hwf : MtStateWfU ms) : ∀ k, MtStateWfU (wakePrefix ms woken wokenSves k)
  | 0 => hwf
  | k + 1 => by
    have ih := wakePrefix_wf (woken := woken) (wokenSves := wokenSves) hwf k
    simp only [wakePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none => exact ih
    | some p =>
      rcases p with ⟨o, wts⟩
      by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true
      · simp only [hcond, ↓reduceIte]
        have hrun : wts.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hprev : (wakePrefix ms woken wokenSves k).threads (k + 1) = some wts := by
          rw [wakePrefix_threads]; simp [show ¬ (k + 1 ≤ k) by omega, GhostMtState.threads_of_lthreads htk]
        exact mtStateWfU_setThread ih hprev hrun rfl
          (fun hnm => hwf.2.2.2.2.1 (k + 1) wts hnm (GhostMtState.threads_of_lthreads htk))
          (fun _ hr => hr)
          (hdep := by change wts.sigTrampolineDepth = 0; exact mtStateWfU_sigTrampolineDepth hwf (GhostMtState.threads_of_lthreads htk))
      · simp [Bool.eq_false_iff.mpr hcond, ih]

private theorem wakePrefix_bupd {Extra : Nat → Iris.GFunctor}
    {ms ms' : GhostMtState} {tid : Tid} {ts parentTs : ThreadState}
    {woken : List Tid} {wokenSves : Tid → SveState}
    (hwf : MtStateWfU ms)
    (hts : ms.threads tid = some ts) (haw : ts.futexWait = none)
    (hpaw : parentTs.futexWait = none)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      (∃ uaddr, wts.futexWait = some uaddr) ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
      (wokenSves wt).pendingMovprfx = none)
    (hms' : ∀ t, ms'.threads t =
      if t == tid then some parentTs
      else
        match ms.lthreads t with
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some (wakeThread wts (wokenSves o))
          else some wts
        | none => none) :
    ∀ k, iprop(ownMtStateAuth (Extra := Extra) ms ∗ blockedRegsPoolU ms k) ⊢
      |==> iprop(ownMtStateAuth (wakePrefix ms woken wokenSves k) ∗
                 blockedRegsPoolU ms' k ∗ wokenRegsPoolU ms ms' tid k)
  | 0 => by
    simp only [wakePrefix, blockedRegsPoolU_zero, wokenRegsPoolU_zero]
    exact (sep_mono .rfl sep_emp.mpr).trans bupd_intro
  | k + 1 => by
    rw [blockedRegsPoolU_succ, blockedRegsPoolU_succ, wokenRegsPoolU_succ]
    refine bupd_step (wakePrefix_bupd hwf hts haw hpaw hwoken hms' k)
      (R := blockedRegOfThreadU ms (k + 1)) (entails_of_eq (by ac_rfl)) ?_
    have hc_prev : GhostMtState.Coupled (wakePrefix ms woken wokenSves k) :=
      mtStateWfU_coupled (wakePrefix_wf hwf k)
    cases htk : ms.lthreads (k + 1) with
    | none =>
      have hwp : wakePrefix ms woken wokenSves (k + 1) = wakePrefix ms woken wokenSves k := by
        simp [wakePrefix, htk]
      rw [hwp]
      have hne_tid : k + 1 ≠ tid := by
        intro heq; rw [heq] at htk
        have := GhostMtState.threads_eq_none_iff ms tid |>.mpr htk
        rw [hts] at this; cases this
      have hth : ms.threads (k + 1) = none := (GhostMtState.threads_eq_none_iff ms (k + 1)).mpr htk
      have hth' : ms'.threads (k + 1) = none := by simp [hms', hne_tid, htk]
      have hb_old : blockedRegOfThreadU (Extra := Extra) ms (k + 1) = iprop(emp) := by
        simp [blockedRegOfThreadU_eq, hth]
      have hb_new : blockedRegOfThreadU (Extra := Extra) ms' (k + 1) = iprop(emp) := by
        simp [blockedRegOfThreadU_eq, hth']
      have hwk : wokenRegOfThreadU (Extra := Extra) ms ms' tid (k + 1) = iprop(emp) := by
        simp [wokenRegOfThreadU_eq, hne_tid, hth]
      rw [hb_old, hb_new, hwk]
      refine Entails.trans ?_ bupd_intro
      exact sep_elim_left.trans (sep_mono .rfl (sep_mono sep_emp.mpr sep_emp.mpr))
    | some p =>
      rcases p with ⟨o, wts⟩
      by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true
      · have hwrun : wts.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hmem : o ∈ woken := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
        have hms_o : ms.ms.threads o = some wts := ((mtStateWfU_coupled hwf).2.1 (k + 1) o wts htk hwrun).2.2
        obtain ⟨wts0, hm0, _, ⟨uaddr0, hwfw0⟩, _, hwmov⟩ := hwoken o hmem
        rw [hms_o] at hm0; cases hm0
        have hwts : ms.threads (k + 1) = some wts := GhostMtState.threads_of_lthreads htk
        have hne : k + 1 ≠ tid := by
          intro heq; rw [heq, hts] at hwts; cases hwts; rw [haw] at hwfw0; cases hwfw0
        have hprev_l : (wakePrefix ms woken wokenSves k).lthreads (k + 1) = some (o, wts) := by
          rw [wakePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by omega, htk]
        have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
        have hwp : wakePrefix ms woken wokenSves (k + 1) =
            (wakePrefix ms woken wokenSves k).setThread (k + 1)
              (wakeThread wts (wokenSves o)) := by
          simp [wakePrefix, htk, hcond]
        have hb_old : blockedRegOfThreadU (Extra := Extra) ms (k + 1) =
            ownMtFrag (atTid (k + 1) (fragRegs (machineRegsOfThread wts))) := by
          simp [blockedRegOfThreadU_eq, hwts, hwrun, hwfw0, hrr]
        have hb_new : blockedRegOfThreadU (Extra := Extra) ms' (k + 1) = iprop(emp) := by
          simp [blockedRegOfThreadU_eq, hms', hne, htk, hcond, wakeThread]
        have hwk : wokenRegOfThreadU (Extra := Extra) ms ms' tid (k + 1) =
            ownMtFrag (atTid (k + 1) (fragRegs (machineRegsOfThread
              (wakeThread wts (wokenSves o))))) := by
          simp [wokenRegOfThreadU_eq, hms', hne, htk, hwts, hwrun, hmem, hwfw0, hrr, wakeThread]
        rw [hwp, hb_old, hb_new, hwk]
        refine bupd_step (mtStateAuth_update_setThread_regs (Extra := Extra)
            (ts' := wakeThread wts (wokenSves o)) hprev_l hc_prev hwrun rfl rfl rfl
            (Nat.le_refl _) rfl rfl rfl hwmov)
          (R := iprop(blockedRegsPoolU ms' k ∗ wokenRegsPoolU ms ms' tid k))
          (entails_of_eq (by ac_rfl)) ?_
        refine Entails.trans ?_ bupd_intro
        exact (entails_of_eq (Q := iprop(
          ownMtStateAuth ((wakePrefix ms woken wokenSves k).setThread (k + 1)
            (wakeThread wts (wokenSves o))) ∗
          blockedRegsPoolU ms' k ∗
          wokenRegsPoolU ms ms' tid k ∗
          ownMtFrag (atTid (k + 1) (fragRegs (machineRegsOfThread
            (wakeThread wts (wokenSves o))))))) (by ac_rfl)).trans
          (sep_mono .rfl (sep_mono sep_emp.mpr .rfl))
      · have hf : (wts.status == .Running && decide (o ∈ woken)) = false :=
          Bool.eq_false_iff.mpr hcond
        have hwp : wakePrefix ms woken wokenSves (k + 1) = wakePrefix ms woken wokenSves k := by
          simp [wakePrefix, htk, hf]
        rw [hwp]
        by_cases htid : k + 1 = tid
        · have hb_old : blockedRegOfThreadU (Extra := Extra) ms (k + 1) = iprop(emp) := by
            simp [blockedRegOfThreadU_eq, htid, hts, haw]
          have hb_new : blockedRegOfThreadU (Extra := Extra) ms' (k + 1) = iprop(emp) := by
            simp [blockedRegOfThreadU_eq, hms', htid, hpaw]
          have hwk : wokenRegOfThreadU (Extra := Extra) ms ms' tid (k + 1) = iprop(emp) := by
            simp [wokenRegOfThreadU_eq, htid]
          rw [hb_old, hb_new, hwk]
          refine Entails.trans ?_ bupd_intro
          exact sep_elim_left.trans
            (sep_mono .rfl (sep_mono sep_emp.mpr sep_emp.mpr))
        · have hwts : ms.threads (k + 1) = some wts := GhostMtState.threads_of_lthreads htk
          have ht' : ms'.threads (k + 1) = ms.threads (k + 1) := by
            simp [hms', htid, htk, hf, hwts]
          have hb_eq : blockedRegOfThreadU (Extra := Extra) ms' (k + 1) =
              blockedRegOfThreadU ms (k + 1) := by
            simp only [blockedRegOfThreadU_eq, ht']
          have hwk : wokenRegOfThreadU (Extra := Extra) ms ms' tid (k + 1) = iprop(emp) := by
            simp only [wokenRegOfThreadU_eq, htid, ↓reduceIte, ht']
            cases ms.threads (k + 1) with
            | none => rfl
            | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
          rw [hb_eq, hwk]
          refine Entails.trans ?_ bupd_intro
          exact (entails_of_eq (Q := iprop(
            ownMtStateAuth (wakePrefix ms woken wokenSves k) ∗
            (blockedRegsPoolU ms' k ∗ blockedRegOfThreadU ms (k + 1)) ∗
            wokenRegsPoolU ms ms' tid k)) (by ac_rfl)).trans
            (sep_mono .rfl (sep_mono .rfl sep_emp.mpr))

private theorem futexKeyCheck_private_ok {vaLim : Nat} {mem : Memory} {uaddr : BitVec 64}
    {requireWrite : Bool}
    (halign : uaddr.toNat % 4 = 0)
    (hva : uaddr.toNat + 4 ≤ vaLim) :
    futexKeyCheck vaLim mem uaddr true requireWrite = .ok () := by
  simp [futexKeyCheck, halign, hva]

private theorem wpOneStep_futex_wake_core {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE ∨
           rb.x1.truncate 32 = FUTEX_WAKE_BITSET_PRIVATE)
    (hval3 : rb.x1.truncate 32 = FUTEX_WAKE_BITSET_PRIVATE → rb.x5.truncate 32 ≠ 0#32)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = uaddr :=
    (readReg64_of_regs_eq hrb Reg.x0).trans huaddr
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := readReg64_of_regs_eq hrb Reg.x1
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := readReg64_of_regs_eq hrb Reg.x2
  have hx5 : (ms.toThreadSingle ts).readReg64 Reg.x5 = rb.x5 := readReg64_of_regs_eq hrb Reg.x5
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX :=
    (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_valid (Extra := Extra) ms)
    fun ⟨_, hsig⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let wakeBitset : BitVec 32 :=
    if (rb.x1.truncate 32 &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET then rb.x5.truncate 32
    else FUTEX_BITSET_MATCH_ANY
  let maxWake : Nat := if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat
  have hnotWait : ((rb.x1.truncate 32 &&& 0xffffff7f#32) == FUTEX_WAIT ||
      ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by
    rcases hop with h | h <;> (rw [h]; decide)
  have hisWake : ((rb.x1.truncate 32 &&& 0xffffff7f#32) == FUTEX_WAKE ||
      (rb.x1.truncate 32 &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET) = true := by
    rcases hop with h | h <;> (rw [h]; decide)
  have hisPriv : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true := by
    rcases hop with h | h <;> (rw [h]; decide)
  have hzeroBitset : (((rb.x1.truncate 32 &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET) &&
      rb.x5.truncate 32 == 0#32) = false := by
    rcases hop with h | h
    · rw [h]
      simp [show ((FUTEX_WAKE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET) = false from by decide]
    · have hnz := hval3 h
      rw [h]
      simp [beq_eq_false_iff_ne.mpr hnz]
  have hkey : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr true false = .ok () :=
    futexKeyCheck_private_ok huaddr_align huaddr_va
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ∃ (woken : List Tid) (wokenSves : Tid → SveState),
          woken.Nodup ∧ woken.length ≤ maxWake ∧
          (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = some uaddr ∧ wts.futexPrivate = true ∧
            (wts.futexBitset &&& wakeBitset) ≠ 0#32 ∧
            (wokenSves wt).vlLen = wts.sve.vlLen ∧ (wokenSves wt).pendingMovprfx = none) ∧
          ms'_raw = { ms.ms with
            threads := fun t =>
              if t == os then
                some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length),
                               pc := ts.pc + 4#64, exclMon := none, sve := sve' }
              else if t ∈ woken then
                (ms.ms.threads t).map (fun wts => wakeThread wts (wokenSves t))
              else ms.ms.threads t } := by
    intro ms'_raw
    simp only [MtSvcStep, MtFutexStep, hthreads, hx8, hx0, hx1, hx2, hx5,
      hnotWait, hisWake, hisPriv, hzeroBitset, hkey, wakeBitset, maxWake, wakeThread,
      show (SYS_FUTEX == SYS_CLONE) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT_GROUP) = false from by decide,
      show (SYS_FUTEX == SYS_GETTID) = false from by decide,
      show (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false from by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw :=
    ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch hmov
      ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, [], fun _ => ts.sve, List.nodup_nil, Nat.zero_le _,
        (fun _ h => nomatch h), rfl⟩)⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨sve', _, hmov', woken, wokenSves, _, hlen, hwoken, hms'_raw⟩ :=
    (hsvc_iff ms'_raw).mp (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  let parentTs : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length),
              pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let ms' : GhostMtState := ms.wakeThreads tid parentTs woken wokenSves
  have hwoken_any : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      (∃ u, wts.futexWait = some u) ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
      (wokenSves wt).pendingMovprfx = none := fun wt hwt => by
    obtain ⟨wts, h1, h2, h3, _, _, h4, h5⟩ := hwoken wt hwt
    exact ⟨wts, h1, h2, ⟨uaddr, h3⟩, h4, h5⟩
  have hos_not_mem : os ∉ woken := by
    intro hm; obtain ⟨wts, hwts, _, hwfw, _⟩ := hwoken os hm
    rw [hos_ms] at hwts; cases hwts; rw [haw] at hwfw; cases hwfw
  have hms'_th : ∀ t, ms'.threads t =
      if t == tid then some parentTs
      else
        match ms.lthreads t with
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some (wakeThread wts (wokenSves o))
          else some wts
        | none => none := by
    intro t
    unfold GhostMtState.threads ms' GhostMtState.wakeThreads
    by_cases ht : t = tid
    · simp [ht]
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
      cases ms.lthreads t with
      | none => rfl
      | some p =>
        rcases p with ⟨o, wts⟩
        by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true <;> simp [hcond, wakeThread]
  let msMid := wakePrefix ms woken wokenSves (ms.nextTid - 1)
  have hmid_l : msMid.lthreads tid = some (os, ts) := by
    rw [wakePrefix_lthreads]
    split
    · rw [hl]; simp [hos_not_mem]
    · exact hl
  have hmid_wf : MtStateWfU msMid := wakePrefix_wf hwf (ms.nextTid - 1)
  have hset_eq : msMid.setThread tid parentTs = ms' := by
    have hos_mid : (msMid.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hmid_l]
    have hos_ms' : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
    have hms_eq : (msMid.setThread tid parentTs).ms = ms'.ms := by
      apply MtState.ext
      · simp only [GhostMtState.setThread, MtState.setThread, msMid, ms',
          GhostMtState.wakeThreads]
        exact wakePrefix_shared ms woken wokenSves (ms.nextTid - 1)
      · funext o
        simp only [GhostMtState.setThread, MtState.setThread, hos_mid, ms',
          GhostMtState.wakeThreads, hos_ms']
        by_cases ho : o = os
        · simp [ho]
        · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte]
          rw [wakePrefix_ms_threads hc (ms.nextTid - 1) o]
          by_cases hm : o ∈ woken
          · obtain ⟨wts, hwts, hwrun, _, _⟩ := hwoken o hm
            obtain ⟨lt, hlt⟩ := hc.2.2.2 o wts hwts hwrun
            have ⟨hlo, hhi⟩ := mtStateWfU_tid_bounds hwf (GhostMtState.threads_of_lthreads hlt)
            simp only [hm, ↓reduceIte, wakeThread]
            split
            · rfl
            · exfalso; rename_i hno
              exact hno ⟨lt, hlo, Nat.le_sub_one_of_lt hhi, wts, hlt, hwrun, hm⟩
          · simp [hm]
    have hlt_eq : (msMid.setThread tid parentTs).lthreads = ms'.lthreads := by
      funext lt
      simp only [GhostMtState.setThread, hos_mid, ms', GhostMtState.wakeThreads, hos_ms']
      by_cases hlt : lt = tid
      · simp [hlt]
      · simp only [beq_eq_false_iff_ne.mpr hlt, Bool.false_eq_true, ↓reduceIte]
        rw [wakePrefix_lthreads]
        by_cases hrange : 1 ≤ lt ∧ lt ≤ ms.nextTid - 1
        · split
          · cases ms.lthreads lt with
            | none => rfl
            | some p => rcases p with ⟨o, wts⟩; simp [wakeThread]
          · contradiction
        · split
          · contradiction
          · have hnone : ms.lthreads lt = none := by
              by_cases h0 : lt = 0
              · subst h0; exact (GhostMtState.threads_eq_none_iff ms 0).mp hwf.2.1
              · have hge_nt : ms.nextTid ≤ lt :=
                  Nat.not_lt.mp fun hlt_nt => hrange ⟨Nat.pos_of_ne_zero h0, Nat.le_sub_one_of_lt hlt_nt⟩
                exact (GhostMtState.threads_eq_none_iff ms lt).mp (hwf.2.2.1 lt hge_nt)
            simp [hnone]
    have hnt_eq : (msMid.setThread tid parentTs).nextLtid = ms'.nextLtid :=
      wakePrefix_nextTid ms woken wokenSves (ms.nextTid - 1)
    cases h1 : msMid.setThread tid parentTs
    cases h2 : ms'
    simp only [h1, h2] at hms_eq hlt_eq hnt_eq
    subst hms_eq; subst hlt_eq; subst hnt_eq; rfl
  have hms'_ms_eq : ms'.ms = ms'_raw := by
    rw [hms'_raw]
    have hos_ms' : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
    simp only [ms', GhostMtState.wakeThreads, hos_ms', parentTs, wakeThread]
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_wakeThreads hc (fun wt hwt => by
      obtain ⟨wts, h1, h2, h3, _⟩ := hwoken wt hwt
      exact ⟨wts, h1, h2, by simp [h3]⟩)
  have hwf' : MtStateWfU ms' :=
    hset_eq ▸ mtStateWfU_setThread_running hmid_wf hmid_l hrun hrun rfl
  have hge' : ms'.shared.groupExit = none := hge
  have hnext' : ms'.nextTid = ms.nextTid := rfl
  have hmon : ExclMonPreservedOrCleared ms ms' := by
    intro t ts0 ht0; rw [hms'_th t] at ht0
    by_cases ht : t = tid
    · simp only [ht, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      exact Or.inl (ht0 ▸ rfl)
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at ht0
      cases h0 : ms.lthreads t with
      | none => simp [h0] at ht0
      | some p =>
        rcases p with ⟨o, wts⟩
        simp only [h0] at ht0
        split at ht0
        · simp only [Option.some.injEq] at ht0; exact Or.inl (ht0 ▸ rfl)
        · simp only [Option.some.injEq] at ht0
          subst ht0; exact Or.inr ⟨wts, GhostMtState.threads_of_lthreads h0, rfl⟩
  have hrb_ts : machineRegsOfThread ts = rb :=
    (machineRegsOfThread_eq_toThreadSingle ms.ms ts).trans hrb
  have hpregs : machineRegsOfThread parentTs = { rb with x0 := BitVec.ofNat 64 woken.length } := by
    rw [machineRegsOfThread_write_x0 (ts := ts) (ts' := parentTs) rfl rfl rfl rfl rfl, hrb_ts]
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    simp [threadNextU_eq, hge', hms'_th, parentTs, hrun, hpc, haw, hrr]
  refine bupd_step (wakePrefix_bupd (Extra := Extra) (parentTs := parentTs)
      hwf hts haw haw hwoken_any hms'_th (ms.nextTid - 1))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  rw [regsOwnAt_eq]
  refine bupd_step (mtStateAuth_update_setThread_regs (Extra := Extra) (ms := msMid)
      (ts' := parentTs) (rb := rb) (rb' := { rb with x0 := BitVec.ofNat 64 woken.length })
      hmid_l (mtStateWfU_coupled hmid_wf) hrun hpregs rfl rfl (Nat.le_refl _) rfl rfl rfl hmov')
    (R := iprop(blockedRegsPoolU ms' (ms.nextTid - 1) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  rw [hset_eq, ← regsOwnAt_eq]
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os ms'_raw) rem
    (R := iprop(ownMtStateAuth ms' ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 woken.length } ∗
      blockedRegsPoolU ms' (ms.nextTid - 1) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      codeWord pc svc0WordU ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms') rfl (Nat.le_of_eq hnext'.symm) hmon)
    (R := iprop(ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem' ∗ erasedTrace ∗
      ownMtStateAuth ms' ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 woken.length } ∗
      blockedRegsPoolU ms' (ms.nextTid - 1) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      codeWord pc svc0WordU ∗ ownSpawnAuth (mtIsMultiThreaded ms)))
    (entails_of_eq (by ac_rfl)) ?_
  have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
    (ms := ms') (tr := tr ++ mtStepEffects prog ms.ms os ms'_raw) (rem := rem') hwf' hge'
  rw [mtIsMultiThreaded_of_nextTid hnext', hnext'] at hsi
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms'_ms_eq, hstep_rel⟩ ?_
  simp only [hnext', Nat.lt_irrefl, ↓reduceIte, htn]
  refine (entails_of_eq (Q := iprop(
      ((ownMtStateAuth ms' ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem' ∗
        blockedRegsPoolU ms' (ms.nextTid - 1) ∗
        ownExclMonAuth ms') ∗
       regsOwnAt tid { rb with x0 := BitVec.ofNat 64 woken.length } ∗
       wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ∗
      (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans
    (sep_elim_left.trans ?_)
  refine sep_mono hsi (sep_mono
    (emp_sep.mpr.trans (sep_mono true_intro
      (exists_intro_trans woken.length
        (mtU_sep_pure_intro_l
          (show woken.length ≤
            (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat) from hlen)
          .rfl))))
    sep_emp.mpr)

/-- Atomic single-step rule for `FUTEX_WAKE_PRIVATE` on `wpOneStepModeStop .tot` (valid in both
    `.tot` and `.div`), waking `n ≤ maxWake` blocked waiters without requiring memory ownership. -/
theorem wpOneStep_futex_wake_private {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) :=
  wpOneStep_futex_wake_core hthreads halign hnr (Or.inl hop)
    (fun h => by rw [hop] at h; exact absurd h (by decide))
    huaddr huaddr_align huaddr_va

/-- Atomic single-step rule for `FUTEX_WAKE_BITSET_PRIVATE` on `wpOneStepModeStop .tot` (valid in
    both `.tot` and `.div`) with any non-zero 32-bit bitset mask (`X5.truncate 32 ≠ 0#32`), waking
    `n ≤ maxWake` matching blocked waiters without requiring memory ownership. -/
theorem wpOneStep_futex_wake_bitset_private {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_BITSET_PRIVATE)
    (hval3 : rb.x5.truncate 32 ≠ 0#32)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) :=
  wpOneStep_futex_wake_core hthreads halign hnr (Or.inr hop) (fun _ => hval3)
    huaddr huaddr_align huaddr_va

/-! ## 3b. `FUTEX_WAKE_OP_PRIVATE` -/

private theorem futexWakeOpCompute_zero_of_some {opCode oldVal oparg newVal : BitVec 32}
    (h : futexWakeOpCompute opCode oldVal oparg = some newVal) :
    ∃ v0, futexWakeOpCompute opCode 0#32 oparg = some v0 := by
  unfold futexWakeOpCompute at h ⊢
  by_cases h0 : opCode == FUTEX_OP_SET
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1 : opCode == FUTEX_OP_ADD
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : opCode == FUTEX_OP_OR
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h3 : opCode == FUTEX_OP_ANDN
        · simp [h3]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h4 : opCode == FUTEX_OP_XOR
          · simp [h4]
          · simp [h4] at h

private theorem wakeThread_invalidateExclMonIfChanged (m1 m2 : Memory)
    (wts : ThreadState) (sve : SveState) :
    wakeThread (wts.invalidateExclMonIfChanged m1 m2) sve = wakeThread wts sve := by
  unfold ThreadState.invalidateExclMonIfChanged
  cases wts.exclMon with
  | none => rfl
  | some _ => dsimp only; split <;> rfl

private theorem invalidateExclMonIfChanged_status (m1 m2 : Memory) (ts : ThreadState) :
    (ts.invalidateExclMonIfChanged m1 m2).status = ts.status := by
  cases ts.exclMon <;> simp [ThreadState.invalidateExclMonIfChanged]

private theorem invalidateExclMonIfChanged_futexWait (m1 m2 : Memory) (ts : ThreadState) :
    (ts.invalidateExclMonIfChanged m1 m2).futexWait = ts.futexWait := by
  cases ts.exclMon <;> simp [ThreadState.invalidateExclMonIfChanged]

private theorem invalidateExclMonIfChanged_sve (m1 m2 : Memory) (ts : ThreadState) :
    (ts.invalidateExclMonIfChanged m1 m2).sve = ts.sve := by
  cases ts.exclMon <;> simp [ThreadState.invalidateExclMonIfChanged]

private theorem wokenRegsPoolU_congr_left {Extra : Nat → Iris.GFunctor}
    {ms1 ms2 ms' : GhostMtState} {tid : Tid} :
    ∀ k, (∀ t, 1 ≤ t → t ≤ k → t ≠ tid →
        wokenRegOfThreadU (Extra := Extra) ms1 ms' tid t =
          wokenRegOfThreadU ms2 ms' tid t) →
      wokenRegsPoolU (Extra := Extra) ms1 ms' tid k =
        wokenRegsPoolU ms2 ms' tid k
  | 0, _ => by simp only [wokenRegsPoolU_zero]
  | k + 1, h => by
    rw [wokenRegsPoolU_succ, wokenRegsPoolU_succ,
      wokenRegsPoolU_congr_left k fun t h1 hle hne => h t h1 (Nat.le_succ_of_le hle) hne]
    by_cases htid : k + 1 = tid
    · simp [wokenRegOfThreadU_eq, htid]
    · rw [h (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) htid]

/-- Atomic single-step rule for `FUTEX_WAKE_OP_PRIVATE` on `wpOneStepModeStop .tot` (valid in both
    `.tot` and `.div`). Requires full write ownership `ptsTo32 uaddr2 (.own 1) oldVal` and the
    caller's exclusive-monitor token `exclMonAt tid r`, atomically updates `*uaddr2` to `newVal`
    while invalidating conflicting sibling monitors, wakes up to `maxWake1` waiters on `uaddr` and
    (when `doWake2 = true`) up to `maxWake2` disjoint waiters on `uaddr2`, and returns
    `n ≤ maxWake1 + maxWake2` in `X0`. -/
theorem wpOneStep_futex_wake_op_private {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr uaddr2 : BitVec 64}
    {oldVal newVal : BitVec 32} {doWake2 : Bool}
    {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_OP_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2 : rb.x4 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hcomp : futexWakeOpCompute (futexWakeOpDecode (rb.x5.truncate 32)).1 oldVal
               (futexWakeOpDecode (rb.x5.truncate 32)).2.2.1 = some newVal)
    (hcmp : futexWakeOpCmp (futexWakeOpDecode (rb.x5.truncate 32)).2.1 oldVal
              (futexWakeOpDecode (rb.x5.truncate 32)).2.2.2 = some doWake2) :
    let maxWake1 : Nat := if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat
    let maxWake2 : Nat :=
      if !doWake2 then 0 else if (rb.x3.truncate 32).toInt ≤ 0 then 1 else (rb.x3.truncate 32).toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr2 (.own 1) oldVal ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ptsTo32 uaddr2 (.own 1) newVal ∗ exclMonAt tid none ∗
          ∃ n : Nat, ⌜n ≤ maxWake1 + maxWake2⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) := by
  intro maxWake1 maxWake2
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal ∗ exclMonAt tid r ∗
      erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ ptsTo32 uaddr2 (.own 1) oldVal ∗ exclMonAt tid r ∗
      erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ptsTo32 uaddr2 (.own 1) oldVal))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_ptsTo32_read (Extra := Extra) (addr := uaddr2) (dq := .own 1) (v := oldVal) hts)
    fun hmem => ?_
  rcases hmem with ⟨hcanRead, hread32, _⟩
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ptsTo32 uaddr2 (.own 1) oldVal))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_ptsTo32_canWrite (Extra := Extra) (addr := uaddr2) (v := oldVal) hts)
    fun hcanWrite => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal ∗
      exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_valid (Extra := Extra) ms)
    fun hv_ms => ?_
  rcases hv_ms with ⟨hva, hsig⟩
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal ∗
      exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hallPerm : ms.shared.mem.allPerm (·.r) uaddr2 4 = true := by
    simp only [Mem.canRead, Bool.and_eq_true] at hcanRead; exact hcanRead.1
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = uaddr :=
    (readReg64_of_regs_eq hrb Reg.x0).trans huaddr
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := readReg64_of_regs_eq hrb Reg.x1
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := readReg64_of_regs_eq hrb Reg.x2
  have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = rb.x3 := readReg64_of_regs_eq hrb Reg.x3
  have hx4 : (ms.toThreadSingle ts).readReg64 Reg.x4 = uaddr2 :=
    (readReg64_of_regs_eq hrb Reg.x4).trans huaddr2
  have hx5 : (ms.toThreadSingle ts).readReg64 Reg.x5 = rb.x5 := readReg64_of_regs_eq hrb Reg.x5
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX :=
    (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  rcases hdec : futexWakeOpDecode (rb.x5.truncate 32) with ⟨opCode, cmpCode, oparg, cmparg⟩
  rw [hdec] at hcomp hcmp
  dsimp only at hcomp hcmp
  obtain ⟨v0, hv0⟩ := futexWakeOpCompute_zero_of_some hcomp
  have hnewVal : (futexWakeOpCompute opCode oldVal oparg).getD oldVal = newVal := by
    rw [hcomp]; rfl
  have hkey1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr true false = .ok () :=
    futexKeyCheck_private_ok huaddr_align huaddr_va
  have hkey2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 true true = .ok () :=
    futexKeyCheck_private_ok huaddr2_align huaddr2_va
  let mem1 : Memory := ms.shared.mem.writeBytes uaddr2 (leBytes32 newVal)
  let threadsBase := MtState.invalidateOtherMonitors ms.ms.threads os ms.shared.mem mem1
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ∃ (woken1 woken2 : List Tid) (wokenSves : Tid → SveState),
          woken1.Nodup ∧ woken2.Nodup ∧
          (∀ wt ∈ woken2, wt ∉ woken1) ∧
          woken1.length ≤ maxWake1 ∧ woken2.length ≤ maxWake2 ∧
          (∀ wt ∈ woken1, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = some uaddr ∧ wts.futexPrivate = true ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
            (wokenSves wt).pendingMovprfx = none) ∧
          (∀ wt ∈ woken2, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = some uaddr2 ∧ wts.futexPrivate = true ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
            (wokenSves wt).pendingMovprfx = none) ∧
          ms'_raw = {
            shared := { ms.shared with mem := mem1 }
            threads := fun t =>
              if t == os then
                some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken1.length + woken2.length)),
                               pc := ts.pc + 4#64, exclMon := none, sve := sve' }
              else if t ∈ woken1 ∨ t ∈ woken2 then
                (ms.ms.threads t).map (fun wts => wakeThread wts (wokenSves t))
              else threadsBase t } := by
    intro ms'_raw
    simp only [MtSvcStep, MtFutexStep, hthreads, hx8, hx0, hx1, hx2, hx3, hx4, hx5, hop,
      hkey1, hkey2, hdec, hv0, hnewVal, hcmp, hallPerm, hcanWrite, hcanRead, hread32,
      mem1, threadsBase, maxWake1, maxWake2, wakeThread,
      show (SYS_FUTEX == SYS_CLONE) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT_GROUP) = false from by decide,
      show (SYS_FUTEX == SYS_GETTID) = false from by decide,
      show (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAIT) = false from by decide,
      show (((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE) = false from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET) = false from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) == FUTEX_REQUEUE) = false from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) == FUTEX_CMP_REQUEUE) = false from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE_OP) = true from by decide,
      show ((FUTEX_WAKE_OP_PRIVATE &&& FUTEX_PRIVATE_FLAG) != 0#32) = true from by decide,
      beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw :=
    ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch hmov
      ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, [], [], fun _ => ts.sve,
        List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h),
        Nat.zero_le _, Nat.zero_le _, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩)⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨sve', _, hmov', woken1, woken2, wokenSves, _, _, _, hlen1, hlen2,
      hwoken1, hwoken2, hms'_raw⟩ :=
    (hsvc_iff ms'_raw).mp (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  let woken : List Tid := woken1 ++ woken2
  have hlen_woken : woken.length = woken1.length + woken2.length := List.length_append
  let parentTs : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length),
              pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let rb' : MachineRegs := { rb with x0 := BitVec.ofNat 64 woken.length }
  let s := ms.toThreadSingle ts
  let s1 : Arm64.State :=
    { (s.writeReg64 Reg.x0 (BitVec.ofNat 64 woken.length)).advancePC with
      mem := mem1, exclMon := none, sve := sve' }
  let ms1 : GhostMtState := ms.applyThreadSingle tid ts s1 none true
  let ts1 : ThreadState := {
    regs := s1.regs, vregs := s1.vregs, sp := s1.sp, pc := s1.pc, pstate := s1.pstate,
    tpidrEl0 := s1.tpidrEl0, fpsr := s1.fpsr, fpcr := s1.fpcr, tbi0 := s1.tbi0,
    dit := s1.dit, exclFails := s1.exclFails, sve := s1.sve, exclMon := none,
    status := s1.status, sigAltStack := s1.os.sigAltStack, sigMask := s1.os.sigMask,
    sigPending := s1.os.sigPending, clearChildTid := ts.clearChildTid, futexWait := none,
    sigTrampolineDepth := ts.sigTrampolineDepth }
  have hrb_ts : machineRegsOfThread ts = rb :=
    (machineRegsOfThread_eq_toThreadSingle ms.ms ts).trans hrb
  have hpregs : machineRegsOfThread parentTs = rb' := by
    rw [machineRegsOfThread_write_x0 (ts := ts) (ts' := parentTs) rfl rfl rfl rfl rfl, hrb_ts]
  have hts1_regs : machineRegsOfThread ts1 = rb' := by
    rw [machineRegsOfThread_write_x0 (ts := ts) (ts' := ts1) rfl rfl rfl rfl rfl, hrb_ts]
  have hms1_shared : ms1.shared = { ms.shared with mem := mem1 } := by
    simp only [ms1, GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle,
      s1, s, CpuState.advancePC, CpuState.writeReg64, MtState.toThreadSingle, hrun]
  have hms1_mem : ms1.shared.mem = mem1 := by rw [hms1_shared]
  have hms1_next : ms1.nextTid = ms.nextTid := rfl
  have hos_ms_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hms1_l_self : ms1.lthreads tid = some (os, ts1) := by
    simp [ms1, GhostMtState.applyThreadSingle, GhostMtState.invalidateOtherLMonitors,
      hos_ms_eq, ts1]
  have hms1_l_ne : ∀ t, t ≠ tid →
      ms1.lthreads t = (ms.lthreads t).map fun (o, wts) =>
        (o, wts.invalidateExclMonIfChanged ms.shared.mem mem1) := by
    intro t hne
    simp [ms1, GhostMtState.applyThreadSingle, GhostMtState.invalidateOtherLMonitors, hne, s1]
  have hms1_ms_ne : ∀ o, o ≠ os → ms1.ms.threads o = threadsBase o := by
    intro o hne
    simp [ms1, GhostMtState.applyThreadSingle, MtState.applyThreadSingle,
      MtState.invalidateOtherMonitors, threadsBase, hos_ms_eq, hne, s1]
  have hwf1 : MtStateWfU ms1 :=
    mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inl hrun)
      (fun _ _ _ => trivial) (fun _ _ => hrun)
  have hc1 : GhostMtState.Coupled ms1 := mtStateWfU_coupled hwf1
  have hms1_ts : ms1.threads tid = some ts1 := GhostMtState.threads_of_lthreads hms1_l_self
  have hts1_run : ts1.status = .Running := hrun
  have hts1_aw : ts1.futexWait = none := rfl
  let ms' : GhostMtState := ms1.wakeThreads tid parentTs woken wokenSves
  have hos_not_woken : os ∉ woken := by
    intro hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · obtain ⟨wts, hwts, _, hwfw, _⟩ := hwoken1 os hm1
      rw [hos_ms] at hwts; cases hwts; rw [haw] at hwfw; cases hwfw
    · obtain ⟨wts, hwts, _, hwfw, _⟩ := hwoken2 os hm2
      rw [hos_ms] at hwts; cases hwts; rw [haw] at hwfw; cases hwfw
  have hwoken_ms1 : ∀ wt ∈ woken, ∃ wts, ms1.ms.threads wt = some wts ∧ wts.status = .Running ∧
      (∃ u, wts.futexWait = some u) ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
      (wokenSves wt).pendingMovprfx = none := by
    intro wt hwt
    have hne_os : wt ≠ os := fun heq => hos_not_woken (heq ▸ hwt)
    rw [hms1_ms_ne wt hne_os]
    simp only [threadsBase, MtState.invalidateOtherMonitors, beq_eq_false_iff_ne.mpr hne_os,
      Bool.false_eq_true, ↓reduceIte]
    rcases List.mem_append.mp hwt with hm1 | hm2
    · obtain ⟨wts, hwts, hwrun, hwfw, _, hvl, hmp⟩ := hwoken1 wt hm1
      refine ⟨wts.invalidateExclMonIfChanged ms.shared.mem mem1, by simp [hwts],
        by rw [invalidateExclMonIfChanged_status]; exact hwrun,
        ⟨uaddr, by rw [invalidateExclMonIfChanged_futexWait]; exact hwfw⟩,
        by rw [invalidateExclMonIfChanged_sve]; exact hvl, hmp⟩
    · obtain ⟨wts, hwts, hwrun, hwfw, _, hvl, hmp⟩ := hwoken2 wt hm2
      refine ⟨wts.invalidateExclMonIfChanged ms.shared.mem mem1, by simp [hwts],
        by rw [invalidateExclMonIfChanged_status]; exact hwrun,
        ⟨uaddr2, by rw [invalidateExclMonIfChanged_futexWait]; exact hwfw⟩,
        by rw [invalidateExclMonIfChanged_sve]; exact hvl, hmp⟩
  have hms'_th : ∀ t, ms'.threads t =
      if t == tid then some parentTs
      else
        match ms1.lthreads t with
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some (wakeThread wts (wokenSves o))
          else some wts
        | none => none := by
    intro t
    unfold GhostMtState.threads ms' GhostMtState.wakeThreads
    by_cases ht : t = tid
    · simp [ht]
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
      cases ms1.lthreads t with
      | none => rfl
      | some p =>
        rcases p with ⟨o, wts⟩
        by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true <;> simp [hcond, wakeThread]
  let msMid := wakePrefix ms1 woken wokenSves (ms1.nextTid - 1)
  have hmid_l : msMid.lthreads tid = some (os, ts1) := by
    rw [wakePrefix_lthreads]
    split
    · rw [hms1_l_self]; simp [hos_not_woken]
    · exact hms1_l_self
  have hmid_wf : MtStateWfU msMid := wakePrefix_wf hwf1 (ms1.nextTid - 1)
  have hset_eq : msMid.setThread tid parentTs = ms' := by
    have hos_mid : (msMid.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hmid_l]
    have hos_ms1 : (ms1.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hms1_l_self]
    have hms_eq : (msMid.setThread tid parentTs).ms = ms'.ms := by
      apply MtState.ext
      · simp only [GhostMtState.setThread, MtState.setThread, msMid, ms',
          GhostMtState.wakeThreads]
        exact wakePrefix_shared ms1 woken wokenSves (ms1.nextTid - 1)
      · funext o
        simp only [GhostMtState.setThread, MtState.setThread, hos_mid, ms',
          GhostMtState.wakeThreads, hos_ms1]
        by_cases ho : o = os
        · simp [ho]
        · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte]
          rw [wakePrefix_ms_threads hc1 (ms1.nextTid - 1) o]
          by_cases hm : o ∈ woken
          · obtain ⟨wts, hwts, hwrun, _, _⟩ := hwoken_ms1 o hm
            obtain ⟨lt, hlt⟩ := hc1.2.2.2 o wts hwts hwrun
            have ⟨hlo, hhi⟩ := mtStateWfU_tid_bounds hwf1 (GhostMtState.threads_of_lthreads hlt)
            simp only [hm, ↓reduceIte, wakeThread]
            split
            · rfl
            · exfalso; rename_i hno
              exact hno ⟨lt, hlo, Nat.le_sub_one_of_lt hhi, wts, hlt, hwrun, hm⟩
          · simp [hm]
    have hlt_eq : (msMid.setThread tid parentTs).lthreads = ms'.lthreads := by
      funext lt
      simp only [GhostMtState.setThread, hos_mid, ms', GhostMtState.wakeThreads, hos_ms1]
      by_cases hlt : lt = tid
      · simp [hlt]
      · simp only [beq_eq_false_iff_ne.mpr hlt, Bool.false_eq_true, ↓reduceIte]
        rw [wakePrefix_lthreads]
        by_cases hrange : 1 ≤ lt ∧ lt ≤ ms1.nextTid - 1
        · split
          · cases ms1.lthreads lt with
            | none => rfl
            | some p => rcases p with ⟨o, wts⟩; simp [wakeThread]
          · contradiction
        · split
          · contradiction
          · have hnone : ms1.lthreads lt = none := by
              by_cases h0 : lt = 0
              · subst h0; exact (GhostMtState.threads_eq_none_iff ms1 0).mp hwf1.2.1
              · have hge_nt : ms1.nextTid ≤ lt :=
                  Nat.not_lt.mp fun hlt_nt => hrange ⟨Nat.pos_of_ne_zero h0, Nat.le_sub_one_of_lt hlt_nt⟩
                exact (GhostMtState.threads_eq_none_iff ms1 lt).mp (hwf1.2.2.1 lt hge_nt)
            simp [hnone]
    have hnt_eq : (msMid.setThread tid parentTs).nextLtid = ms'.nextLtid :=
      wakePrefix_nextTid ms1 woken wokenSves (ms1.nextTid - 1)
    cases h1 : msMid.setThread tid parentTs
    cases h2 : ms'
    simp only [h1, h2] at hms_eq hlt_eq hnt_eq
    subst hms_eq; subst hlt_eq; subst hnt_eq; rfl
  have hms'_ms_eq : ms'.ms = ms'_raw := by
    rw [hms'_raw]
    have hos_ms1 : (ms1.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hms1_l_self]
    apply MtState.ext
    · exact hms1_shared
    · funext o
      simp only [ms', GhostMtState.wakeThreads, hos_ms1]
      by_cases ho : o = os
      · simp [ho, parentTs, hlen_woken]
      · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte]
        rw [hms1_ms_ne o ho]
        by_cases hm : o ∈ woken
        · have hm_or : o ∈ woken1 ∨ o ∈ woken2 := List.mem_append.mp hm
          simp only [hm, hm_or, ↓reduceIte, threadsBase, MtState.invalidateOtherMonitors,
            beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, Option.map_map]
          cases ms.ms.threads o with
          | none => rfl
          | some wts =>
            simp only [Option.map_some, Function.comp, Option.some.injEq]
            exact wakeThread_invalidateExclMonIfChanged ms.shared.mem mem1 wts (wokenSves o)
        · have hm_not : ¬ (o ∈ woken1 ∨ o ∈ woken2) := fun h => hm (List.mem_append.mpr h)
          simp [hm, hm_not]
  have hstep_rel : GhostMtStepRel ms ms' tid := by
    refine ⟨Or.inl rfl, fun t hne _ => ?_⟩
    rw [hms'_th t]
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hms1_l_ne t hne]
    cases hl_t : ms.lthreads t with
    | none => exact Or.inl (by simp [GhostMtState.threads, hl_t])
    | some p =>
      rcases p with ⟨o, wts⟩
      simp only [Option.map_some]
      rw [invalidateExclMonIfChanged_status]
      by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true
      · simp only [hcond, ↓reduceIte]
        have hwrun : wts.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hmem : o ∈ woken := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
        have hms_o : ms.ms.threads o = some wts := (hc.2.1 t o wts hl_t hwrun).2.2
        have hfw_some : wts.futexWait.isSome = true := by
          rcases List.mem_append.mp hmem with hm1 | hm2
          · obtain ⟨wts0, hm0, _, hfw0, _⟩ := hwoken1 o hm1
            rw [hms_o] at hm0; cases hm0; simp [hfw0]
          · obtain ⟨wts0, hm0, _, hfw0, _⟩ := hwoken2 o hm2
            rw [hms_o] at hm0; cases hm0; simp [hfw0]
        exact Or.inr (Or.inr (Or.inl ⟨wts, wokenSves o, GhostMtState.threads_of_lthreads hl_t,
          hwrun, hfw_some, by rw [wakeThread_invalidateExclMonIfChanged]; rfl⟩))
      · have hf : (wts.status == .Running && decide (o ∈ woken)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (Or.inl ⟨ms.shared.mem, mem1, by simp [GhostMtState.threads, hl_t]⟩)
  have hwf' : MtStateWfU ms' :=
    hset_eq ▸ mtStateWfU_setThread_running hmid_wf hmid_l hts1_run hrun rfl
  have hge' : ms'.shared.groupExit = none := by
    change ms1.shared.groupExit = none; rw [hms1_shared]; exact hge
  have hnext' : ms'.nextTid = ms.nextTid := rfl
  have hmon_1' : ExclMonPreservedOrCleared ms1 ms' := by
    intro t ts0 ht0; rw [hms'_th t] at ht0
    by_cases ht : t = tid
    · simp only [ht, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      exact Or.inl (ht0 ▸ rfl)
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at ht0
      cases h0 : ms1.lthreads t with
      | none => simp [h0] at ht0
      | some p =>
        rcases p with ⟨o, wts⟩
        simp only [h0] at ht0
        split at ht0
        · simp only [Option.some.injEq] at ht0; exact Or.inl (ht0 ▸ rfl)
        · simp only [Option.some.injEq] at ht0
          subst ht0; exact Or.inr ⟨wts, GhostMtState.threads_of_lthreads h0, rfl⟩
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    simp [threadNextU_eq, hge', hms'_th, parentTs, hrun, hpc, haw, hrr]
  -- Stage 1: update `ownMtStateAuth` from `ms` to `ms1` (write `*uaddr2 := newVal`, `X0 := woken.length`)
  let oldF : MtMachineFrag :=
    atTid tid (fragRegs rb • fragPtsTo uaddr2 (.own 1) (leBytes32 oldVal))
  let newF : MtMachineFrag :=
    atTid tid (fragRegs rb' • fragPtsTo uaddr2 (.own 1) (leBytes32 newVal))
  have hos_eq1 : ms1.toLinuxOsState = ms.toLinuxOsState := by
    rw [toLinuxOsState_applyThreadSingle_os_eq hl hc hrun rfl rfl rfl]; rfl
  have hva1 : UserVaMapped ms1.shared.mem := by
    rw [hms1_mem]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva uaddr2 (leBytes32 newVal)
  have hfrozen1 : ∀ a, (ms.shared.mem.perm a).frozen = true →
      ms1.shared.mem.cells a = ms.shared.mem.cells a := by
    rw [hms1_mem]; exact AtomSep.LinuxMem.writeBytes_keepsFrozen hcanWrite
  have hupd_st1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag oldF) ⊢
      |==> iprop(ownMtStateAuth ms1 ∗ ownMtFrag newF) := by
    refine ownMtStateAuth_frag_update (ms := ms) (ms' := ms1) (f := oldF) (f' := newF)
      hva1 (mtSigStateInv_applyThreadSingle_sigEq hts hsig rfl rfl rfl)
      (fun ff _ _ hmr' => ?_)
      (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
      (fun ff hd => mtDitRel_applyThreadSingle hts rfl (mtDitRel_mono_right hd))
      (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
      (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h rfl)
      (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h hmov')
      (hhw' := fun ff _ hhw =>
        mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms1) (f := oldF) (f' := newF)
          (fun t' => by simp only [oldF, newF, atTid, toThreadCpu]; split <;> rfl)
          (fun t' => by simp only [oldF, newF, atTid, toThreadCpu]; split <;> rfl)
          rfl rfl rfl rfl
          (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw)
    refine ⟨fun t' hne => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases heq : t' = tid
      · subst heq
        have hne_old : ((oldF • ff).threads t') ≠ {} := by
          intro h0
          have hr0 := congrArg ThreadCpuFrag.regs h0
          simp only [oldF, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_regs, toThreadCpu, fragRegs, AtomSep.fragRegsCore] at hr0
          change ORA.op (some (Excl.excl (DiscreteVal.mk rb))) (ff.threads t').regs = none at hr0
          exact (exclOptRel_op_some_frame_none (P := fun _ => False) (v := rb)
            (by rw [hr0]; trivial)).2
        obtain ⟨ts0, hts0, hc0⟩ := hmr'.1 t' hne_old
        rw [hts] at hts0; cases hts0
        refine ⟨ts1, hms1_ts, ?_⟩
        simp only [oldF, newF, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte] at hc0 ⊢
        have hfr : (ff.threads t').regs = none :=
          (exclOptRel_op_some_frame_none (v := rb) hc0.1).1
        refine ⟨?_, hc0.2.1, hc0.2.2.1, hc0.2.2.2.1, hc0.2.2.2.2.1, hc0.2.2.2.2.2.1,
          hc0.2.2.2.2.2.2.1, hc0.2.2.2.2.2.2.2⟩
        change ExclOptRel (fun r => machineRegsOfThread ts1 = r)
          (ORA.op (some (Excl.excl (DiscreteVal.mk rb'))) (ff.threads t').regs)
        rw [hfr]; exact hts1_regs
      · have hsame : (newF • ff).threads t' = (oldF • ff).threads t' := by
          simp [newF, oldF, atTid, heq]
        rw [hsame] at hne ⊢
        obtain ⟨ts0, hts0, hc0⟩ := hmr'.1 t' hne
        refine ⟨ts0.invalidateExclMonIfChanged ms.shared.mem s1.mem, ?_,
          threadCpuRel_invalidateExclMonIfChanged hc0⟩
        rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ heq]
        simp [hts0]
    · have hlinOld : (oldF • ff).linux =
          LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 oldVal) • ff.linux := by
        simp only [oldF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 oldVal)) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id]
      have hlinNew : (newF • ff).linux =
          LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 newVal) • ff.linux := by
        simp only [newF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 newVal)) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id]
      have hshOld := hmr'.2.1
      rw [hlinOld] at hshOld; rw [hlinNew]
      exact ⟨hshOld.1, hshOld.2.1, hshOld.2.2⟩
    · have hlinOld : (oldF • ff).linux =
          LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 oldVal) • ff.linux := by
        simp only [oldF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 oldVal)) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id]
      have hlinNew : (newF • ff).linux =
          LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 newVal) • ff.linux := by
        simp only [newF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 newVal)) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id]
      rw [hms1_mem, hos_eq1, hlinNew]
      dsimp only [mem1]
      exact linuxMemRel_upd_ptsTo_writeBytes (addr := uaddr2) (oldBs := leBytes32 oldVal)
        (newBs := leBytes32 newVal) rfl (hlinOld ▸ hmr'.2.2.1)
    · have hcodeEq : (newF • ff).linux.codeMem = (oldF • ff).linux.codeMem := by
        funext a
        simp only [newF, oldF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 newVal)).codeMem a • ff.linux.codeMem a =
          (({} : LinuxMemFrag) • LinuxMemFrag.fragPtsTo uaddr2 (.own 1) (leBytes32 oldVal)).codeMem a • ff.linux.codeMem a
        rfl
      have hrxEq : (newF • ff).rxStage = (oldF • ff).rxStage := rfl
      refine ⟨fun a ag hag => hmr'.2.2.2.1.1 a ag (hcodeEq ▸ hag), fun a r hr => ?_⟩
      obtain ⟨b, hag, hperm, hlf, hr8, hrank⟩ := hmr'.2.2.2.1.2 a r (hrxEq ▸ hr)
      have hfrz : (ms.shared.mem.perm a).frozen = true := by rw [hperm]; rfl
      have hcell : ms1.shared.mem.cells a = ms.shared.mem.cells a := hfrozen1 a hfrz
      refine ⟨b, hag, ?_, ?_, ?_, hrank⟩
      · change ms1.shared.mem.perm a = some Perm.rx
        simp only [Mem.perm, hcell]; exact hperm
      · change ms1.shared.mem.isLazyFree a = false
        simp only [Mem.isLazyFree, hcell]; exact hlf
      · change ms1.shared.mem.read8 a = b
        simp only [Mem.read8, hcell]; exact hr8
    · exact hmr'.2.2.2.2.1
    · exact hmr'.2.2.2.2.2
  have hfold_old :
      iprop(regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 uaddr2 (.own 1) oldVal) ⊢
        ownMtFrag oldF := by
    rw [regsOwnAt_eq, ptsTo32_eq_atTid tid, ← ownMtFrag_op, ← atTid_op]
  have hunfold_new :
      ownMtFrag (Extra := Extra) newF ⊢
        iprop(regsOwnAt tid rb' ∗ ptsTo32 uaddr2 (.own 1) newVal) := by
    rw [regsOwnAt_eq, ptsTo32_eq_atTid tid, ← ownMtFrag_op, ← atTid_op]
  refine bupd_step
    ((sep_mono .rfl hfold_old).trans (hupd_st1.trans (bupd_mono (sep_mono .rfl hunfold_new))))
    (R := iprop(codeWord pc svc0WordU ∗ exclMonAt tid r ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  -- Stage 2: update `ownExclMonAuth` from `ms` to `ms1` via `exclMon_step_write`
  refine bupd_step (exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
      (s' := s1) (newMon := none) (r := r))
    (R := iprop(ownMtStateAuth ms1 ∗ regsOwnAt tid rb' ∗ ptsTo32 uaddr2 (.own 1) newVal ∗
      codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) ?_
  -- Stage 3: rewrite `blockedRegsPoolU ms` to `blockedRegsPoolU ms1` and wake `woken1 ++ woken2`
  rw [← blockedRegsPoolU_applyThreadSingle (Extra := Extra) (s' := s1) (newMon := none)
      (invOthers := true) hts haw]
  refine bupd_step (wakePrefix_bupd (Extra := Extra) (parentTs := parentTs)
      hwf1 hms1_ts hts1_aw haw hwoken_ms1 hms'_th (ms1.nextTid - 1))
    (R := iprop(regsOwnAt tid rb' ∗ ptsTo32 uaddr2 (.own 1) newVal ∗ exclMonAt tid none ∗
      codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ ownExclMonAuth ms1))
    (entails_of_eq (by ac_rfl)) ?_
  -- Stage 4: update `tid` from `ts1` to `parentTs` (same regs, restores `ts.futexBitset`)
  refine bupd_step (mtStateAuth_update_setThread_same_regs (Extra := Extra) (ms := msMid)
      (ts' := parentTs) hmid_l (mtStateWfU_coupled hmid_wf) hts1_run
      (hpregs.trans hts1_regs.symm) rfl rfl (Nat.le_refl _) rfl rfl rfl hmov')
    (R := iprop(blockedRegsPoolU ms' (ms1.nextTid - 1) ∗ wokenRegsPoolU ms1 ms' tid (ms1.nextTid - 1) ∗
      regsOwnAt tid rb' ∗ ptsTo32 uaddr2 (.own 1) newVal ∗ exclMonAt tid none ∗
      codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ ownExclMonAuth ms1))
    (entails_of_eq (by ac_rfl)) ?_
  rw [hset_eq]
  -- Stage 5: update trace channel and `ownExclMonAuth` from `ms1` to `ms'`
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os ms'_raw) rem
    (R := iprop(ownMtStateAuth ms' ∗ blockedRegsPoolU ms' (ms1.nextTid - 1) ∗
      wokenRegsPoolU ms1 ms' tid (ms1.nextTid - 1) ∗ regsOwnAt tid rb' ∗
      ptsTo32 uaddr2 (.own 1) newVal ∗ exclMonAt tid none ∗ codeWord pc svc0WordU ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownExclMonAuth ms1))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms1) (ms' := ms')
      rfl (Nat.le_refl _) hmon_1')
    (R := iprop(ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem' ∗ erasedTrace ∗
      ownMtStateAuth ms' ∗ blockedRegsPoolU ms' (ms1.nextTid - 1) ∗
      wokenRegsPoolU ms1 ms' tid (ms1.nextTid - 1) ∗ regsOwnAt tid rb' ∗
      ptsTo32 uaddr2 (.own 1) newVal ∗ exclMonAt tid none ∗ codeWord pc svc0WordU ∗
      ownSpawnAuth (mtIsMultiThreaded ms)))
    (entails_of_eq (by ac_rfl)) ?_
  have hwoken_eq : wokenRegsPoolU (Extra := Extra) ms1 ms' tid (ms.nextTid - 1) =
      wokenRegsPoolU ms ms' tid (ms.nextTid - 1) :=
    wokenRegsPoolU_congr_left (ms.nextTid - 1) fun t _ _ hne => by
      simp only [wokenRegOfThreadU_eq, hne, ↓reduceIte]
      rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hne]
      simp only [↓reduceIte]
      cases ms.threads t with
      | none => rfl
      | some ts0 =>
        cases ms'.threads t with
        | none => rfl
        | some ts' =>
          simp only [Option.map_some, invalidateExclMonIfChanged_status,
            invalidateExclMonIfChanged_futexWait]
  rw [hms1_next, hwoken_eq]
  have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
    (ms := ms') (tr := tr ++ mtStepEffects prog ms.ms os ms'_raw) (rem := rem') hwf' hge'
  rw [mtIsMultiThreaded_of_nextTid hnext', hnext'] at hsi
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms'_ms_eq, hstep_rel⟩ ?_
  simp only [hnext', Nat.lt_irrefl, ↓reduceIte, htn]
  refine (entails_of_eq (Q := iprop(
      ((ownMtStateAuth ms' ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem' ∗
        blockedRegsPoolU ms' (ms.nextTid - 1) ∗
        ownExclMonAuth ms') ∗
       (ptsTo32 uaddr2 (.own 1) newVal ∗ exclMonAt tid none ∗ regsOwnAt tid rb') ∗
       wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ∗
      (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans
    (sep_elim_left.trans ?_)
  refine sep_mono hsi (sep_mono
    (emp_sep.mpr.trans (sep_mono true_intro
      (sep_mono .rfl (sep_mono .rfl
        (exists_intro_trans woken.length
          (mtU_sep_pure_intro_l (by omega) .rfl))))))
    sep_emp.mpr)

/-! ## 3c. `FUTEX_REQUEUE_PRIVATE` & `FUTEX_CMP_REQUEUE_PRIVATE` -/

private theorem bv32_slt_zero_eq_false {v : BitVec 32} (h : 0 ≤ v.toInt) :
    v.slt 0#32 = false := by
  rw [Bool.eq_false_iff]
  intro hlt
  rw [BitVec.slt_iff_toInt_lt] at hlt
  change v.toInt < 0 at hlt
  omega

private def requeueThread (rts : ThreadState) (uaddr2 : BitVec 64) : ThreadState :=
  { rts with futexWait := some uaddr2 }

private def requeuePrefix (ms : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) :
    Nat → GhostMtState
  | 0 => ms
  | k + 1 =>
    let prev := requeuePrefix ms requeued uaddr2 k
    match ms.lthreads (k + 1) with
    | some (o, rts) =>
      if rts.status == .Running && decide (o ∈ requeued) then
        prev.setThread (k + 1) (requeueThread rts uaddr2)
      else prev
    | none => prev

private theorem requeuePrefix_shared (ms : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) :
    ∀ k, (requeuePrefix ms requeued uaddr2 k).shared = ms.shared
  | 0 => rfl
  | k + 1 => by
    simp only [requeuePrefix]
    cases ms.lthreads (k + 1) with
    | none => exact requeuePrefix_shared ms requeued uaddr2 k
    | some p =>
      rcases p with ⟨o, rts⟩
      dsimp only
      split
      · simp [GhostMtState.setThread, GhostMtState.shared, MtState.setThread,
          requeuePrefix_shared ms requeued uaddr2 k]
      · exact requeuePrefix_shared ms requeued uaddr2 k

private theorem requeuePrefix_nextTid (ms : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) :
    ∀ k, (requeuePrefix ms requeued uaddr2 k).nextTid = ms.nextTid
  | 0 => rfl
  | k + 1 => by
    simp only [requeuePrefix]
    cases ms.lthreads (k + 1) with
    | none => exact requeuePrefix_nextTid ms requeued uaddr2 k
    | some p =>
      rcases p with ⟨o, rts⟩
      dsimp only
      split
      · simp [GhostMtState.setThread, GhostMtState.nextTid,
          requeuePrefix_nextTid ms requeued uaddr2 k]
      · exact requeuePrefix_nextTid ms requeued uaddr2 k

private theorem requeuePrefix_lthreads (ms : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) :
    ∀ k t, (requeuePrefix ms requeued uaddr2 k).lthreads t =
      if 1 ≤ t ∧ t ≤ k then
        match ms.lthreads t with
        | some (o, rts) =>
          if rts.status == .Running && decide (o ∈ requeued) then
            some (o, requeueThread rts uaddr2)
          else some (o, rts)
        | none => none
      else ms.lthreads t
  | 0, t => by
    have hno : ¬ (1 ≤ t ∧ t ≤ 0) := fun ⟨h1, h0⟩ =>
      Nat.not_succ_le_zero 0 (Nat.le_trans h1 h0)
    simp only [hno, ↓reduceIte]; rfl
  | k + 1, t => by
    have ih := requeuePrefix_lthreads ms requeued uaddr2 k t
    have ihk := requeuePrefix_lthreads ms requeued uaddr2 k (k + 1)
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    simp only [hnotle, _root_.and_false, ↓reduceIte] at ihk
    have hle_iff : t ≠ k + 1 → (t ≤ k ↔ t ≤ k + 1) := fun ht =>
      ⟨Nat.le_succ_of_le, fun h => Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h ht)⟩
    simp only [requeuePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none =>
      rw [ih]
      by_cases ht : t = k + 1
      · subst ht; simp [htk]
      · simp [hle_iff ht]
    | some p =>
      rcases p with ⟨o, rts⟩
      by_cases hcond : (rts.status == .Running && decide (o ∈ requeued)) = true
      · simp only [hcond, ↓reduceIte, GhostMtState.setThread]
        have hos_eq : ((requeuePrefix ms requeued uaddr2 k).osTid (k + 1)).getD (k + 1) = o := by
          simp [GhostMtState.osTid, ihk, htk]
        rw [hos_eq]
        by_cases ht : t = k + 1
        · subst ht; simp [htk, hcond]
        · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ih, hle_iff ht]
      · have hf : (rts.status == .Running && decide (o ∈ requeued)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
        by_cases ht : t = k + 1
        · subst ht; simp [htk, hf]
        · simp [hle_iff ht]

private theorem requeuePrefix_threads (ms : GhostMtState) (requeued : List Tid) (uaddr2 : BitVec 64) :
    ∀ k t, (requeuePrefix ms requeued uaddr2 k).threads t =
      if 1 ≤ t ∧ t ≤ k then
        match ms.lthreads t with
        | some (o, rts) =>
          if rts.status == .Running && decide (o ∈ requeued) then
            some (requeueThread rts uaddr2)
          else some rts
        | none => none
      else ms.threads t := by
  intro k t
  unfold GhostMtState.threads
  rw [requeuePrefix_lthreads]
  split
  · cases ms.lthreads t with
    | none => rfl
    | some p =>
      rcases p with ⟨o, rts⟩
      by_cases hc : (rts.status == .Running && decide (o ∈ requeued)) = true <;> simp [hc]
  · rfl

open Classical in
private theorem requeuePrefix_ms_threads {ms : GhostMtState} {requeued : List Tid}
    {uaddr2 : BitVec 64} (hc : GhostMtState.Coupled ms) :
    ∀ k o, (requeuePrefix ms requeued uaddr2 k).ms.threads o =
      if ∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
          rts.status = .Running ∧ o ∈ requeued then
        (ms.ms.threads o).map (fun rts => requeueThread rts uaddr2)
      else ms.ms.threads o
  | 0, o => by
    have hno : ¬ ∃ lt, 1 ≤ lt ∧ lt ≤ 0 ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
        rts.status = .Running ∧ o ∈ requeued := by
      rintro ⟨lt, h1, h0, _⟩; exact Nat.not_succ_le_zero 0 (Nat.le_trans h1 h0)
    simp only [hno, ↓reduceIte]; rfl
  | k + 1, o => by
    have ih := requeuePrefix_ms_threads (requeued := requeued) (uaddr2 := uaddr2) hc k o
    have ihk := requeuePrefix_lthreads ms requeued uaddr2 k (k + 1)
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    simp only [hnotle, _root_.and_false, ↓reduceIte] at ihk
    simp only [requeuePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none =>
      rw [ih]
      have hiff : (∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
            rts.status = .Running ∧ o ∈ requeued) ↔
          (∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
            rts.status = .Running ∧ o ∈ requeued) := by
        constructor
        · rintro ⟨lt, h1, hle, h⟩; exact ⟨lt, h1, Nat.le_succ_of_le hle, h⟩
        · rintro ⟨lt, h1, hle, rts, hlt, hr, hm⟩
          by_cases heq : lt = k + 1
          · subst heq; rw [htk] at hlt; cases hlt
          · exact ⟨lt, h1, Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq), rts, hlt, hr, hm⟩
      simp [hiff]
    | some p =>
      rcases p with ⟨o0, rts0⟩
      by_cases hcond : (rts0.status == .Running && decide (o0 ∈ requeued)) = true
      · simp only [hcond, ↓reduceIte, GhostMtState.setThread, MtState.setThread]
        have hos_eq : ((requeuePrefix ms requeued uaddr2 k).osTid (k + 1)).getD (k + 1) = o0 := by
          simp [GhostMtState.osTid, ihk, htk]
        rw [hos_eq]
        have hrun0 : rts0.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hmem0 : o0 ∈ requeued := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
        by_cases ho : o = o0
        · subst ho
          have hms0 : ms.ms.threads o = some rts0 := (hc.2.1 (k + 1) o rts0 htk hrun0).2.2
          have hex : ∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
              rts.status = .Running ∧ o ∈ requeued :=
            ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.le_refl _, rts0, htk, hrun0, hmem0⟩
          simp [hex, hms0]
        · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte, ih]
          have hiff : (∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
                rts.status = .Running ∧ o ∈ requeued) ↔
              (∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
                rts.status = .Running ∧ o ∈ requeued) := by
            constructor
            · rintro ⟨lt, h1, hle, h⟩; exact ⟨lt, h1, Nat.le_succ_of_le hle, h⟩
            · rintro ⟨lt, h1, hle, rts, hlt, hr, hm⟩
              by_cases heq : lt = k + 1
              · subst heq; rw [htk] at hlt; cases hlt; exact absurd rfl ho
              · exact ⟨lt, h1, Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq), rts, hlt, hr, hm⟩
          simp [hiff]
      · have hf : (rts0.status == .Running && decide (o0 ∈ requeued)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
        have hiff : (∃ lt, 1 ≤ lt ∧ lt ≤ k ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
              rts.status = .Running ∧ o ∈ requeued) ↔
            (∃ lt, 1 ≤ lt ∧ lt ≤ k + 1 ∧ ∃ rts, ms.lthreads lt = some (o, rts) ∧
              rts.status = .Running ∧ o ∈ requeued) := by
          constructor
          · rintro ⟨lt, h1, hle, h⟩; exact ⟨lt, h1, Nat.le_succ_of_le hle, h⟩
          · rintro ⟨lt, h1, hle, rts, hlt, hr, hm⟩
            by_cases heq : lt = k + 1
            · subst heq; rw [htk] at hlt; cases hlt
              have ht : (rts0.status == .Running && decide (o ∈ requeued)) = true := by
                simp [hr, hm]; rfl
              exact absurd ht hcond
            · exact ⟨lt, h1, Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq), rts, hlt, hr, hm⟩
        simp [hiff]

private theorem requeuePrefix_wf {ms : GhostMtState} {requeued : List Tid} {uaddr2 : BitVec 64}
    (hwf : MtStateWfU ms) : ∀ k, MtStateWfU (requeuePrefix ms requeued uaddr2 k)
  | 0 => hwf
  | k + 1 => by
    have ih := requeuePrefix_wf (requeued := requeued) (uaddr2 := uaddr2) hwf k
    simp only [requeuePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none => exact ih
    | some p =>
      rcases p with ⟨o, rts⟩
      by_cases hcond : (rts.status == .Running && decide (o ∈ requeued)) = true
      · simp only [hcond, ↓reduceIte]
        have hrun : rts.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hprev_l : (requeuePrefix ms requeued uaddr2 k).lthreads (k + 1) = some (o, rts) := by
          rw [requeuePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by omega, htk]
        exact mtStateWfU_setThread_running ih hprev_l hrun hrun rfl
      · simp [Bool.eq_false_iff.mpr hcond, ih]

private theorem requeuePrefix_bupd {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {requeued : List Tid} {uaddr2 : BitVec 64}
    (hwf : MtStateWfU ms) (hmov_ms : MtMovprfxInv ms) :
    ∀ k, ownMtStateAuth (Extra := Extra) ms ⊢
      |==> ownMtStateAuth (requeuePrefix ms requeued uaddr2 k)
  | 0 => bupd_intro
  | k + 1 => by
    have ih := requeuePrefix_bupd (Extra := Extra) (requeued := requeued) (uaddr2 := uaddr2) hwf hmov_ms k
    refine ih.trans ((bupd_mono ?_).trans bupd_idem.mp)
    simp only [requeuePrefix]
    cases htk : ms.lthreads (k + 1) with
    | none => exact bupd_intro
    | some p =>
      rcases p with ⟨o, rts⟩
      by_cases hcond : (rts.status == .Running && decide (o ∈ requeued)) = true
      · simp only [hcond, ↓reduceIte]
        have hrun : rts.status = .Running :=
          execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcond).1
        have hprev_l : (requeuePrefix ms requeued uaddr2 k).lthreads (k + 1) = some (o, rts) := by
          rw [requeuePrefix_lthreads]; simp [show ¬ (k + 1 ≤ k) by omega, htk]
        have hc_prev : GhostMtState.Coupled (requeuePrefix ms requeued uaddr2 k) :=
          mtStateWfU_coupled (requeuePrefix_wf hwf k)
        have hmov_r : (requeueThread rts uaddr2).sve.pendingMovprfx = none :=
          mtMovprfxInv_toThreadSingle hmov_ms (GhostMtState.threads_of_lthreads htk)
        exact mtStateAuth_update_setThread_same_regs (Extra := Extra)
          (ts' := requeueThread rts uaddr2) hprev_l hc_prev hrun rfl rfl rfl
          (Nat.le_refl _) rfl rfl rfl hmov_r (hmon := Or.inr rfl)
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact bupd_intro

private theorem futex_requeue_wake_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState}
    {tr : List Arm64.Effect} {rem : Nat} {pc uaddr uaddr2 : BitVec 64}
    {rb : MachineRegs} {woken requeued : List Tid}
    {wokenSves : Tid → SveState} {sve' : SveState} {ms'_raw : MtState}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts))
    (hrun : ts.status = .Running) (hpc : ts.pc = pc) (haw : ts.futexWait = none)
    (hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb)
    (hmov_ms : MtMovprfxInv ms) (hmov' : sve'.pendingMovprfx = none)
    (hdisj : ∀ rt ∈ requeued, rt ∉ woken)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
      (wokenSves wt).pendingMovprfx = none)
    (hreq : ∀ rt ∈ requeued, ∃ rts, ms.ms.threads rt = some rts ∧ rts.status = .Running ∧
      rts.futexWait = some uaddr)
    (hms'_raw : ms'_raw = { ms.ms with
      threads := fun t =>
        if t == os then
          some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken.length + requeued.length)),
                         pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        else if t ∈ woken then
          (ms.ms.threads t).map (fun wts => wakeThread wts (wokenSves t))
        else if t ∈ requeued then
          (ms.ms.threads t).map (fun rts => requeueThread rts uaddr2)
        else ms.ms.threads t }) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
      |==> iprop(∃ ms' : GhostMtState,
        ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧
          threadNextU ms' tid = .runnable (pc + 4#64) ∧ ms'.nextTid = ms.nextTid⌝ ∗
        MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
        regsOwnAt tid { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) } ∗
        wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) := by
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_not_woken : os ∉ woken := by
    intro hm; obtain ⟨wts, hwts, _, hwfw, _⟩ := hwoken os hm
    rw [hos_ms] at hwts; cases hwts; rw [haw] at hwfw; cases hwfw
  have hos_not_req : os ∉ requeued := by
    intro hm; obtain ⟨rts, hrts, _, hrfw⟩ := hreq os hm
    rw [hos_ms] at hrts; cases hrts; rw [haw] at hrfw; cases hrfw
  let msReq : GhostMtState := requeuePrefix ms requeued uaddr2 (ms.nextTid - 1)
  have hreq_wf : MtStateWfU msReq := requeuePrefix_wf hwf (ms.nextTid - 1)
  have hcReq : GhostMtState.Coupled msReq := mtStateWfU_coupled hreq_wf
  have hreq_shared : msReq.shared = ms.shared := requeuePrefix_shared ms requeued uaddr2 (ms.nextTid - 1)
  have hreq_next : msReq.nextTid = ms.nextTid := requeuePrefix_nextTid ms requeued uaddr2 (ms.nextTid - 1)
  have hreq_l_tid : msReq.lthreads tid = some (os, ts) := by
    rw [requeuePrefix_lthreads]
    split
    · rw [hl]; simp [hos_not_req]
    · exact hl
  have hreq_ts : msReq.threads tid = some ts := GhostMtState.threads_of_lthreads hreq_l_tid
  have hreq_ms_threads : ∀ o, msReq.ms.threads o =
      if o ∈ requeued then (ms.ms.threads o).map (fun rts => requeueThread rts uaddr2)
      else ms.ms.threads o := by
    intro o
    rw [requeuePrefix_ms_threads hc (ms.nextTid - 1) o]
    by_cases hm : o ∈ requeued
    · obtain ⟨rts, hrts, hrrun, _⟩ := hreq o hm
      obtain ⟨lt, hlt⟩ := hc.2.2.2 o rts hrts hrrun
      have ⟨hlo, hhi⟩ := mtStateWfU_tid_bounds hwf (GhostMtState.threads_of_lthreads hlt)
      simp only [hm, ↓reduceIte]
      split
      · rfl
      · exfalso; rename_i hno
        exact hno ⟨lt, hlo, Nat.le_sub_one_of_lt hhi, rts, hlt, hrrun, hm⟩
    · simp [hm]
  have hwoken_req : ∀ wt ∈ woken, ∃ wts, msReq.ms.threads wt = some wts ∧ wts.status = .Running ∧
      (∃ u, wts.futexWait = some u) ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
      (wokenSves wt).pendingMovprfx = none := by
    intro wt hwt
    have hnot_req : wt ∉ requeued := fun hmr => hdisj wt hmr hwt
    rw [hreq_ms_threads wt]
    simp only [hnot_req, ↓reduceIte]
    obtain ⟨wts, h1, h2, h3, h4, h5⟩ := hwoken wt hwt
    exact ⟨wts, h1, h2, ⟨uaddr, h3⟩, h4, h5⟩
  let parentTs : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken.length + requeued.length)),
              pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let ms' : GhostMtState := msReq.wakeThreads tid parentTs woken wokenSves
  have hms'_th : ∀ t, ms'.threads t =
      if t == tid then some parentTs
      else
        match msReq.lthreads t with
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some (wakeThread wts (wokenSves o))
          else some wts
        | none => none := by
    intro t
    unfold GhostMtState.threads ms' GhostMtState.wakeThreads
    by_cases ht : t = tid
    · simp [ht]
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
      cases msReq.lthreads t with
      | none => rfl
      | some p =>
        rcases p with ⟨o, wts⟩
        by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true <;>
          simp [hcond, wakeThread]
  let msMid := wakePrefix msReq woken wokenSves (msReq.nextTid - 1)
  have hmid_l : msMid.lthreads tid = some (os, ts) := by
    rw [wakePrefix_lthreads]
    split
    · rw [hreq_l_tid]; simp [hos_not_woken]
    · exact hreq_l_tid
  have hmid_wf : MtStateWfU msMid := wakePrefix_wf hreq_wf (msReq.nextTid - 1)
  have hset_eq : msMid.setThread tid parentTs = ms' := by
    have hos_mid : (msMid.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hmid_l]
    have hos_req : (msReq.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hreq_l_tid]
    have hms_eq : (msMid.setThread tid parentTs).ms = ms'.ms := by
      apply MtState.ext
      · simp only [GhostMtState.setThread, MtState.setThread, msMid, ms',
          GhostMtState.wakeThreads]
        exact wakePrefix_shared msReq woken wokenSves (msReq.nextTid - 1)
      · funext o
        simp only [GhostMtState.setThread, MtState.setThread, hos_mid, ms',
          GhostMtState.wakeThreads, hos_req]
        by_cases ho : o = os
        · simp [ho]
        · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte]
          rw [wakePrefix_ms_threads hcReq (msReq.nextTid - 1) o]
          by_cases hm : o ∈ woken
          · obtain ⟨wts, hwts, hwrun, _, _⟩ := hwoken_req o hm
            obtain ⟨lt, hlt⟩ := hcReq.2.2.2 o wts hwts hwrun
            have ⟨hlo, hhi⟩ := mtStateWfU_tid_bounds hreq_wf (GhostMtState.threads_of_lthreads hlt)
            simp only [hm, ↓reduceIte, wakeThread]
            split
            · rfl
            · exfalso; rename_i hno
              exact hno ⟨lt, hlo, Nat.le_sub_one_of_lt hhi, wts, hlt, hwrun, hm⟩
          · simp [hm]
    have hlt_eq : (msMid.setThread tid parentTs).lthreads = ms'.lthreads := by
      funext lt
      simp only [GhostMtState.setThread, hos_mid, ms', GhostMtState.wakeThreads, hos_req]
      by_cases hlt : lt = tid
      · simp [hlt]
      · simp only [beq_eq_false_iff_ne.mpr hlt, Bool.false_eq_true, ↓reduceIte]
        rw [wakePrefix_lthreads]
        by_cases hrange : 1 ≤ lt ∧ lt ≤ msReq.nextTid - 1
        · split
          · cases msReq.lthreads lt with
            | none => rfl
            | some p => rcases p with ⟨o, wts⟩; simp [wakeThread]
          · contradiction
        · split
          · contradiction
          · have hnone : msReq.lthreads lt = none := by
              by_cases h0 : lt = 0
              · subst h0; exact (GhostMtState.threads_eq_none_iff msReq 0).mp hreq_wf.2.1
              · have hge_nt : msReq.nextTid ≤ lt :=
                  Nat.not_lt.mp fun hlt_nt => hrange ⟨Nat.pos_of_ne_zero h0, Nat.le_sub_one_of_lt hlt_nt⟩
                exact (GhostMtState.threads_eq_none_iff msReq lt).mp (hreq_wf.2.2.1 lt hge_nt)
            simp [hnone]
    have hnt_eq : (msMid.setThread tid parentTs).nextLtid = ms'.nextLtid :=
      wakePrefix_nextTid msReq woken wokenSves (msReq.nextTid - 1)
    cases h1 : msMid.setThread tid parentTs
    cases h2 : ms'
    simp only [h1, h2] at hms_eq hlt_eq hnt_eq
    subst hms_eq; subst hlt_eq; subst hnt_eq; rfl
  have hms'_ms_eq : ms'.ms = ms'_raw := by
    rw [hms'_raw]
    have hos_req : (msReq.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hreq_l_tid]
    apply MtState.ext
    · exact hreq_shared
    · funext o
      simp only [ms', GhostMtState.wakeThreads, hos_req]
      by_cases ho : o = os
      · simp [ho, parentTs]
      · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte]
        rw [hreq_ms_threads o]
        by_cases hm : o ∈ woken
        · have hnot_req : o ∉ requeued := fun hmr => hdisj o hmr hm
          simp [hm, hnot_req, wakeThread]
        · by_cases hmr : o ∈ requeued
          · simp [hm, hmr]
          · simp [hm, hmr]
  have hstep_rel : GhostMtStepRel ms ms' tid := by
    refine ⟨Or.inl hreq_next, fun t hne hlt => ?_⟩
    rw [hms'_th t]
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : t = 0
    · subst h0
      have hn0 : ms.lthreads 0 = none := (GhostMtState.threads_eq_none_iff ms 0).mp hwf.2.1
      have hnr0 : msReq.lthreads 0 = none := (GhostMtState.threads_eq_none_iff msReq 0).mp hreq_wf.2.1
      rw [hnr0]; exact Or.inl (by simp [GhostMtState.threads, hn0])
    · have hrange : 1 ≤ t ∧ t ≤ ms.nextTid - 1 := ⟨Nat.pos_of_ne_zero h0, Nat.le_sub_one_of_lt hlt⟩
      dsimp only [msReq]
      rw [requeuePrefix_lthreads]
      simp only [hrange.1, hrange.2, _root_.and_self, ↓reduceIte]
      cases hl_t : ms.lthreads t with
      | none => exact Or.inl (by simp [GhostMtState.threads, hl_t])
      | some p =>
        rcases p with ⟨o, wts⟩
        by_cases hcondR : (wts.status == .Running && decide (o ∈ requeued)) = true
        · simp only [hcondR, ↓reduceIte]
          have hwrun : wts.status = .Running :=
            execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcondR).1
          have hmemR : o ∈ requeued := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcondR).2
          have hnotW : o ∉ woken := hdisj o hmemR
          have hms_o : ms.ms.threads o = some wts := (hc.2.1 t o wts hl_t hwrun).2.2
          obtain ⟨rts0, hm0, _, hrfw0⟩ := hreq o hmemR
          rw [hms_o] at hm0; cases hm0
          simp only [show decide (o ∈ woken) = false from decide_eq_false hnotW, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          exact Or.inr (Or.inr (Or.inr ⟨wts, uaddr2, GhostMtState.threads_of_lthreads hl_t,
            hwrun, by simp [hrfw0], rfl⟩))
        · have hfR : (wts.status == .Running && decide (o ∈ requeued)) = false :=
            Bool.eq_false_iff.mpr hcondR
          simp only [hfR, Bool.false_eq_true, ↓reduceIte]
          by_cases hcondW : (wts.status == .Running && decide (o ∈ woken)) = true
          · simp only [hcondW, ↓reduceIte]
            have hwrun : wts.status = .Running :=
              execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcondW).1
            have hmemW : o ∈ woken := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcondW).2
            have hms_o : ms.ms.threads o = some wts := (hc.2.1 t o wts hl_t hwrun).2.2
            obtain ⟨wts0, hm0, _, hwfw0, _⟩ := hwoken o hmemW
            rw [hms_o] at hm0; cases hm0
            exact Or.inr (Or.inr (Or.inl ⟨wts, wokenSves o, GhostMtState.threads_of_lthreads hl_t,
              hwrun, by simp [hwfw0], rfl⟩))
          · have hfW : (wts.status == .Running && decide (o ∈ woken)) = false :=
              Bool.eq_false_iff.mpr hcondW
            simp only [hfW, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl (by simp [GhostMtState.threads, hl_t])
  have hwf' : MtStateWfU ms' :=
    hset_eq ▸ mtStateWfU_setThread_running hmid_wf hmid_l hrun hrun rfl
  have hge' : ms'.shared.groupExit = none := by
    change msReq.shared.groupExit = none; rw [hreq_shared]; exact hge
  have hnext' : ms'.nextTid = ms.nextTid := hreq_next
  have hmon : ExclMonPreservedOrCleared ms ms' := by
    intro t ts0 ht0; rw [hms'_th t] at ht0
    by_cases ht : t = tid
    · simp only [ht, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      exact Or.inl (ht0 ▸ rfl)
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at ht0
      dsimp only [msReq] at ht0
      rw [requeuePrefix_lthreads] at ht0
      by_cases hrange : 1 ≤ t ∧ t ≤ ms.nextTid - 1
      · simp only [hrange.1, hrange.2, _root_.and_self, ↓reduceIte] at ht0
        cases h0 : ms.lthreads t with
        | none => simp [h0] at ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [h0] at ht0
          by_cases hcondR : (wts.status == .Running && decide (o ∈ requeued)) = true
          · simp only [hcondR, ↓reduceIte] at ht0
            by_cases hcondW : ((requeueThread wts uaddr2).status == .Running && decide (o ∈ woken)) = true
            · simp only [hcondW, ↓reduceIte, Option.some.injEq] at ht0
              exact Or.inl (ht0 ▸ rfl)
            · simp only [Bool.eq_false_iff.mpr hcondW, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at ht0
              subst ht0; exact Or.inr ⟨wts, GhostMtState.threads_of_lthreads h0, rfl⟩
          · simp only [Bool.eq_false_iff.mpr hcondR, Bool.false_eq_true, ↓reduceIte] at ht0
            by_cases hcondW : (wts.status == .Running && decide (o ∈ woken)) = true
            · simp only [hcondW, ↓reduceIte, Option.some.injEq] at ht0
              exact Or.inl (ht0 ▸ rfl)
            · simp only [Bool.eq_false_iff.mpr hcondW, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at ht0
              subst ht0; exact Or.inr ⟨wts, GhostMtState.threads_of_lthreads h0, rfl⟩
      · simp only [hrange, ↓reduceIte] at ht0
        cases h0 : ms.lthreads t with
        | none => simp [h0] at ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [h0] at ht0
          by_cases hcondW : (wts.status == .Running && decide (o ∈ woken)) = true
          · simp only [hcondW, ↓reduceIte, Option.some.injEq] at ht0
            exact Or.inl (ht0 ▸ rfl)
          · simp only [Bool.eq_false_iff.mpr hcondW, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at ht0
            subst ht0; exact Or.inr ⟨wts, GhostMtState.threads_of_lthreads h0, rfl⟩
  have hrb_ts : machineRegsOfThread ts = rb :=
    (machineRegsOfThread_eq_toThreadSingle ms.ms ts).trans hrb
  have hpregs : machineRegsOfThread parentTs =
      { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) } := by
    rw [machineRegsOfThread_write_x0 (ts := ts) (ts' := parentTs) rfl rfl rfl rfl rfl, hrb_ts]
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    simp [threadNextU_eq, hge', hms'_th, parentTs, hrun, hpc, haw, hrr]
  have hblk_eq : blockedRegsPoolU (Extra := Extra) msReq (ms.nextTid - 1) =
      blockedRegsPoolU ms (ms.nextTid - 1) :=
    blockedRegsPoolU_congr fun t h1 hle => by
      simp only [blockedRegOfThreadU_eq, msReq, requeuePrefix_threads, h1, hle, _root_.and_self,
        ↓reduceIte]
      cases hl_t : ms.lthreads t with
      | none => simp [GhostMtState.threads, hl_t]
      | some p =>
        rcases p with ⟨o, rts⟩
        by_cases hcondR : (rts.status == .Running && decide (o ∈ requeued)) = true
        · have hrrun : rts.status = .Running :=
            execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcondR).1
          have hmemR : o ∈ requeued := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcondR).2
          have hms_o : ms.ms.threads o = some rts := (hc.2.1 t o rts hl_t hrrun).2.2
          obtain ⟨rts0, hm0, _, hrfw0⟩ := hreq o hmemR
          rw [hms_o] at hm0; cases hm0
          have hth : ms.threads t = some rts := GhostMtState.threads_of_lthreads hl_t
          have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
          dsimp only; rw [hcondR]
          simp only [↓reduceIte, hth, hrrun, hrfw0, requeueThread, hrr,
            Option.isSome_some, Bool.and_self]
          rfl
        · have hfR : (rts.status == .Running && decide (o ∈ requeued)) = false :=
            Bool.eq_false_iff.mpr hcondR
          simp [hfR, GhostMtState.threads, hl_t]
  have hwoken_eq : wokenRegsPoolU (Extra := Extra) msReq ms' tid (ms.nextTid - 1) =
      wokenRegsPoolU ms ms' tid (ms.nextTid - 1) :=
    wokenRegsPoolU_congr_left (ms.nextTid - 1) fun t h1 hle hne => by
      simp only [wokenRegOfThreadU_eq, hne, ↓reduceIte, msReq, requeuePrefix_threads, h1, hle,
        _root_.and_self]
      cases hl_t : ms.lthreads t with
      | none => simp [GhostMtState.threads, hl_t]
      | some p =>
        rcases p with ⟨o, rts⟩
        by_cases hcondR : (rts.status == .Running && decide (o ∈ requeued)) = true
        · have hrrun : rts.status = .Running :=
            execStatus_eq_running_of_beq ((Bool.and_eq_true _ _).mp hcondR).1
          have hmemR : o ∈ requeued := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcondR).2
          have hms_o : ms.ms.threads o = some rts := (hc.2.1 t o rts hl_t hrrun).2.2
          obtain ⟨rts0, hm0, _, hrfw0⟩ := hreq o hmemR
          rw [hms_o] at hm0; cases hm0
          have hth : ms.threads t = some rts := GhostMtState.threads_of_lthreads hl_t
          simp only [hcondR, ↓reduceIte, hth]
          cases ms'.threads t with
          | none => rfl
          | some ts' => simp [hrrun, hrfw0, requeueThread]
        · have hfR : (rts.status == .Running && decide (o ∈ requeued)) = false :=
            Bool.eq_false_iff.mpr hcondR
          simp [hfR, GhostMtState.threads, hl_t]
  have hreq_bupd : ownMtStateAuth (Extra := Extra) ms ⊢ |==> ownMtStateAuth msReq :=
    requeuePrefix_bupd (Extra := Extra) (requeued := requeued) (uaddr2 := uaddr2)
      hwf hmov_ms (ms.nextTid - 1)
  refine bupd_step hreq_bupd
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  rw [← hblk_eq, ← hreq_next]
  refine bupd_step (wakePrefix_bupd (Extra := Extra) (parentTs := parentTs)
      hreq_wf hreq_ts haw haw hwoken_req hms'_th (msReq.nextTid - 1))
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  rw [regsOwnAt_eq]
  refine bupd_step (mtStateAuth_update_setThread_regs (Extra := Extra) (ms := msMid)
      (ts' := parentTs) (rb := rb)
      (rb' := { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) })
      hmid_l (mtStateWfU_coupled hmid_wf) hrun hpregs rfl rfl (Nat.le_refl _) rfl rfl rfl hmov')
    (R := iprop(blockedRegsPoolU ms' (msReq.nextTid - 1) ∗
      wokenRegsPoolU msReq ms' tid (msReq.nextTid - 1) ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  rw [hset_eq, ← regsOwnAt_eq, hreq_next, hwoken_eq]
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os ms'_raw) rem
    (R := iprop(ownMtStateAuth ms' ∗
      regsOwnAt tid { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) } ∗
      blockedRegsPoolU ms' (ms.nextTid - 1) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms')
      (by change msReq.shared.mem = ms.shared.mem; rw [hreq_shared])
      (Nat.le_of_eq hnext'.symm) hmon)
    (R := iprop(ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem' ∗ erasedTrace ∗
      ownMtStateAuth ms' ∗
      regsOwnAt tid { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) } ∗
      blockedRegsPoolU ms' (ms.nextTid - 1) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      ownSpawnAuth (mtIsMultiThreaded ms)))
    (entails_of_eq (by ac_rfl)) ?_
  have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
    (ms := ms') (tr := tr ++ mtStepEffects prog ms.ms os ms'_raw) (rem := rem') hwf' hge'
  rw [mtIsMultiThreaded_of_nextTid hnext', hnext'] at hsi
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms'_ms_eq, hstep_rel, htn, hnext'⟩ ?_
  refine (entails_of_eq (Q := iprop(
      ((ownMtStateAuth ms' ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem' ∗
        blockedRegsPoolU ms' (ms.nextTid - 1) ∗
        ownExclMonAuth ms') ∗
       regsOwnAt tid { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) } ∗
       wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ∗
      erasedTrace)) (by ac_rfl)).trans (sep_elim_left.trans ?_)
  exact sep_mono hsi .rfl

/-- Atomic single-step rule for `FUTEX_REQUEUE_PRIVATE` on `wpOneStepModeStop .tot` (valid in
    both `.tot` and `.div`). Wakes up to `X2` waiters on `uaddr` and requeues up to `X3` remaining
    waiters from `uaddr` to `uaddr2` without requiring memory ownership, returning
    `n ≤ (X2.truncate 32).toNat + (X3.truncate 32).toNat` in `X0`. -/
theorem wpOneStep_futex_requeue_private {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr uaddr2 : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_REQUEUE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2 : rb.x4 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hval_nonneg : 0 ≤ (rb.x2.truncate 32).toInt)
    (hval2_nonneg : 0 ≤ (rb.x3.truncate 32).toInt) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_valid (Extra := Extra) ms)
    fun ⟨_, hsig⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = uaddr :=
    (readReg64_of_regs_eq hrb Reg.x0).trans huaddr
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := readReg64_of_regs_eq hrb Reg.x1
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := readReg64_of_regs_eq hrb Reg.x2
  have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = rb.x3 := readReg64_of_regs_eq hrb Reg.x3
  have hx4 : (ms.toThreadSingle ts).readReg64 Reg.x4 = uaddr2 :=
    (readReg64_of_regs_eq hrb Reg.x4).trans huaddr2
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX :=
    (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  have hval_slt : (rb.x2.truncate 32).slt 0#32 = false := bv32_slt_zero_eq_false hval_nonneg
  have hval2_slt : (rb.x3.truncate 32).slt 0#32 = false := bv32_slt_zero_eq_false hval2_nonneg
  have hkey1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr true false = .ok () :=
    futexKeyCheck_private_ok huaddr_align huaddr_va
  have hkey2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 true false = .ok () :=
    futexKeyCheck_private_ok huaddr2_align huaddr2_va
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ∃ (woken requeued : List Tid) (wokenSves : Tid → SveState),
          woken.Nodup ∧ requeued.Nodup ∧
          (∀ rt ∈ requeued, rt ∉ woken) ∧
          woken.length ≤ (rb.x2.truncate 32).toNat ∧
          requeued.length ≤ (rb.x3.truncate 32).toNat ∧
          (requeued = [] ∨ woken.length = (rb.x2.truncate 32).toNat) ∧
          (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = some uaddr ∧ wts.futexPrivate = true ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
            (wokenSves wt).pendingMovprfx = none) ∧
          (∀ rt ∈ requeued, ∃ rts, ms.ms.threads rt = some rts ∧ rts.status = .Running ∧
            rts.futexWait = some uaddr ∧ rts.futexPrivate = true) ∧
          ms'_raw = { ms.ms with
            threads := fun t =>
              if t == os then
                some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken.length + requeued.length)),
                               pc := ts.pc + 4#64, exclMon := none, sve := sve' }
              else if t ∈ woken then
                (ms.ms.threads t).map (fun wts => wakeThread wts (wokenSves t))
              else if t ∈ requeued then
                (ms.ms.threads t).map (fun rts => requeueThread rts uaddr2)
              else ms.ms.threads t } := by
    intro ms'_raw
    simp only [MtSvcStep, MtFutexStep, hthreads, hx8, hx0, hx1, hx2, hx3, hx4, hop,
      hval_slt, hval2_slt, hkey1, hkey2, wakeThread, requeueThread,
      show (SYS_FUTEX == SYS_CLONE) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT_GROUP) = false from by decide,
      show (SYS_FUTEX == SYS_GETTID) = false from by decide,
      show (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false from by decide,
      show ((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAIT) = false from by decide,
      show (((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
      show ((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE) = false from by decide,
      show ((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET) = false from by decide,
      show ((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_REQUEUE) = true from by decide,
      show ((FUTEX_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_CMP_REQUEUE) = false from by decide,
      show ((FUTEX_REQUEUE_PRIVATE &&& FUTEX_PRIVATE_FLAG) != 0#32) = true from by decide,
      beq_self_eq_true, Bool.or_self, Bool.true_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw :=
    ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch hmov
      ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, [], [], fun _ => ts.sve,
        List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h),
        Nat.zero_le _, Nat.zero_le _, Or.inl rfl,
        (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩)⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨sve', _, hmov', woken, requeued, wokenSves, _, _, hdisj, hlenW, hlenR, _,
      hwoken, hreq, hms'_raw⟩ :=
    (hsvc_iff ms'_raw).mp (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  refine bupd_step (futex_requeue_wake_step (Extra := Extra) (prog := prog) (stop := stop)
      hwf hge hl hrun hpc haw hrb hmov_ms hmov' hdisj
      (fun wt hwt => let ⟨wts, h1, h2, h3, _, h4, h5⟩ := hwoken wt hwt; ⟨wts, h1, h2, h3, h4, h5⟩)
      (fun rt hrt => let ⟨rts, h1, h2, h3, _⟩ := hreq rt hrt; ⟨rts, h1, h2, h3⟩) hms'_raw)
    (R := codeWord (Extra := Extra) pc svc0WordU) (entails_of_eq (by ac_rfl)) ?_
  refine sep_exists_right.mp.trans (exists_elim fun ms' => ?_)
  refine (entails_of_eq (Q := iprop(
      ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧
        threadNextU ms' tid = .runnable (pc + 4#64) ∧ ms'.nextTid = ms.nextTid⌝ ∗
      (MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
       regsOwnAt tid { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) } ∗
       wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ∗
      codeWord pc svc0WordU)) (by ac_rfl)).trans
    (mtU_sep_pure_elim_l fun ⟨hms'_eq, hstep_rel, htn, hnext'⟩ => ?_)
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms'_eq, hstep_rel⟩ ?_
  simp only [hnext', Nat.lt_irrefl, ↓reduceIte, htn]
  refine sep_elim_left.trans ?_
  refine sep_mono .rfl (sep_mono
    (emp_sep.mpr.trans (sep_mono true_intro
      (exists_intro_trans (woken.length + requeued.length)
        (mtU_sep_pure_intro_l (Nat.add_le_add hlenW hlenR) .rfl))))
    sep_emp.mpr)

/-- Atomic single-step rule for `FUTEX_CMP_REQUEUE_PRIVATE` on `wpOneStepModeStop .tot` (valid in
    both `.tot` and `.div`). Requires fractional read ownership `ptsTo32 uaddr dq curVal`
    (preserved unchanged), returning `-EAGAIN` if `curVal ≠ X5.truncate 32` or waking/requeuing
    up to `(X2.truncate 32).toNat + (X3.truncate 32).toNat` waiters otherwise. -/
theorem wpOneStep_futex_cmp_requeue_private {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr uaddr2 : BitVec 64}
    {dq : DFrac} {curVal : BitVec 32} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_CMP_REQUEUE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2 : rb.x4 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hval_nonneg : 0 ≤ (rb.x2.truncate 32).toInt)
    (hval2_nonneg : 0 ≤ (rb.x3.truncate 32).toInt) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr dq curVal ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ ptsTo32 uaddr dq curVal ∗
          ((⌜curVal ≠ rb.x5.truncate 32⌝ ∗ regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
           (⌜curVal = rb.x5.truncate 32⌝ ∗
             ∃ n : Nat,
               ⌜n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat⌝ ∗
               regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })))) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ ptsTo32 uaddr dq curVal))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_ptsTo32_read (Extra := Extra) (addr := uaddr) (dq := dq) (v := curVal) hts)
    fun hmem => ?_
  rcases hmem with ⟨hcanRead, hread32, _⟩
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_valid (Extra := Extra) ms)
    fun ⟨_, hsig⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hallPerm : ms.shared.mem.allPerm (·.r) uaddr 4 = true := by
    simp only [Mem.canRead, Bool.and_eq_true] at hcanRead; exact hcanRead.1
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = uaddr :=
    (readReg64_of_regs_eq hrb Reg.x0).trans huaddr
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := readReg64_of_regs_eq hrb Reg.x1
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := readReg64_of_regs_eq hrb Reg.x2
  have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = rb.x3 := readReg64_of_regs_eq hrb Reg.x3
  have hx4 : (ms.toThreadSingle ts).readReg64 Reg.x4 = uaddr2 :=
    (readReg64_of_regs_eq hrb Reg.x4).trans huaddr2
  have hx5 : (ms.toThreadSingle ts).readReg64 Reg.x5 = rb.x5 := readReg64_of_regs_eq hrb Reg.x5
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX :=
    (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  have hval_slt : (rb.x2.truncate 32).slt 0#32 = false := bv32_slt_zero_eq_false hval_nonneg
  have hval2_slt : (rb.x3.truncate 32).slt 0#32 = false := bv32_slt_zero_eq_false hval2_nonneg
  have hkey1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr true false = .ok () :=
    futexKeyCheck_private_ok huaddr_align huaddr_va
  have hkey2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 true false = .ok () :=
    futexKeyCheck_private_ok huaddr2_align huaddr2_va
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        if curVal != rb.x5.truncate 32 then
          ms'_raw = ms.ms.setThread os
            { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64,
                      exclMon := none, sve := sve' }
        else
          ∃ (woken requeued : List Tid) (wokenSves : Tid → SveState),
            woken.Nodup ∧ requeued.Nodup ∧
            (∀ rt ∈ requeued, rt ∉ woken) ∧
            woken.length ≤ (rb.x2.truncate 32).toNat ∧
            requeued.length ≤ (rb.x3.truncate 32).toNat ∧
            (requeued = [] ∨ woken.length = (rb.x2.truncate 32).toNat) ∧
            (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
              wts.futexWait = some uaddr ∧ wts.futexPrivate = true ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
              (wokenSves wt).pendingMovprfx = none) ∧
            (∀ rt ∈ requeued, ∃ rts, ms.ms.threads rt = some rts ∧ rts.status = .Running ∧
              rts.futexWait = some uaddr ∧ rts.futexPrivate = true) ∧
            ms'_raw = { ms.ms with
              threads := fun t =>
                if t == os then
                  some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken.length + requeued.length)),
                                 pc := ts.pc + 4#64, exclMon := none, sve := sve' }
                else if t ∈ woken then
                  (ms.ms.threads t).map (fun wts => wakeThread wts (wokenSves t))
                else if t ∈ requeued then
                  (ms.ms.threads t).map (fun rts => requeueThread rts uaddr2)
                else ms.ms.threads t } := by
    intro ms'_raw
    simp only [MtSvcStep, MtFutexStep, hthreads, hx8, hx0, hx1, hx2, hx3, hx4, hx5, hop,
      hval_slt, hval2_slt, hkey1, hkey2, hallPerm, hcanRead, hread32, wakeThread, requeueThread,
      show (SYS_FUTEX == SYS_CLONE) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT) = false from by decide,
      show (SYS_FUTEX == SYS_EXIT_GROUP) = false from by decide,
      show (SYS_FUTEX == SYS_GETTID) = false from by decide,
      show (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false from by decide,
      show ((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAIT) = false from by decide,
      show (((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false from by decide,
      show ((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE) = false from by decide,
      show ((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_WAKE_BITSET) = false from by decide,
      show ((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_REQUEUE) = false from by decide,
      show ((FUTEX_CMP_REQUEUE_PRIVATE &&& 0xffffff7f#32) == FUTEX_CMP_REQUEUE) = true from by decide,
      show ((FUTEX_CMP_REQUEUE_PRIVATE &&& FUTEX_PRIVATE_FLAG) != 0#32) = true from by decide,
      beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.false_or, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw := by
    by_cases hval : curVal = rb.x5.truncate 32
    · refine ⟨{ ms.ms with
          threads := fun t =>
            if t == os then
              some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (0 + 0)),
                             pc := ts.pc + 4#64, exclMon := none, sve := ts.sve }
            else if t ∈ ([] : List Tid) then
              (ms.ms.threads t).map (fun wts => wakeThread wts ts.sve)
            else if t ∈ ([] : List Tid) then
              (ms.ms.threads t).map (fun rts => requeueThread rts uaddr2)
            else ms.ms.threads t },
        MtStep.exec_svc hge hos_ms hrun haw hfetch hmov
          ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, ?_⟩)⟩
      simp only [hval, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], [], fun _ => ts.sve, List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h),
        Nat.zero_le _, Nat.zero_le _, Or.inl rfl,
        (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩
    · refine ⟨ms.ms.setThread os
          { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64,
                    exclMon := none, sve := ts.sve },
        MtStep.exec_svc hge hos_ms hrun haw hfetch hmov
          ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, ?_⟩)⟩
      simp only [bne_iff_ne.mpr hval, ↓reduceIte]
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨sve', _, hmov', hbr⟩ := (hsvc_iff ms'_raw).mp
    (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  by_cases hval : curVal = rb.x5.truncate 32
  · simp only [hval, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbr
    rcases hbr with ⟨woken, requeued, wokenSves, _, _, hdisj, hlenW, hlenR, _,
      hwoken, hreq, hms'_raw⟩
    refine bupd_step (futex_requeue_wake_step (Extra := Extra) (prog := prog) (stop := stop)
        hwf hge hl hrun hpc haw hrb hmov_ms hmov' hdisj
        (fun wt hwt => let ⟨wts, h1, h2, h3, _, h4, h5⟩ := hwoken wt hwt; ⟨wts, h1, h2, h3, h4, h5⟩)
        (fun rt hrt => let ⟨rts, h1, h2, h3, _⟩ := hreq rt hrt; ⟨rts, h1, h2, h3⟩) hms'_raw)
      (R := iprop(codeWord (Extra := Extra) pc svc0WordU ∗ ptsTo32 uaddr dq curVal))
      (entails_of_eq (by ac_rfl)) ?_
    refine sep_exists_right.mp.trans (exists_elim fun ms' => ?_)
    refine (entails_of_eq (Q := iprop(
        ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧
          threadNextU ms' tid = .runnable (pc + 4#64) ∧ ms'.nextTid = ms.nextTid⌝ ∗
        (MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
         (ptsTo32 uaddr dq curVal ∗
          regsOwnAt tid { rb with x0 := BitVec.ofNat 64 (woken.length + requeued.length) }) ∗
         wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ∗
        codeWord pc svc0WordU)) (by ac_rfl)).trans
      (mtU_sep_pure_elim_l fun ⟨hms'_eq, hstep_rel, htn, hnext'⟩ => ?_)
    refine Entails.trans ?_ bupd_intro
    refine Entails.trans ?_ (exists_intro ms')
    refine mtU_sep_pure_intro_l ⟨hms'_eq, hstep_rel⟩ ?_
    simp only [hnext', Nat.lt_irrefl, ↓reduceIte, htn]
    refine sep_elim_left.trans ?_
    refine sep_mono .rfl (sep_mono
      (emp_sep.mpr.trans (sep_mono true_intro
        (sep_mono .rfl (or_intro_right_trans
          (mtU_sep_pure_intro_l hval
            (exists_intro_trans (woken.length + requeued.length)
              (mtU_sep_pure_intro_l (Nat.add_le_add hlenW hlenR) .rfl)))))))
      sep_emp.mpr)
  · simp only [bne_iff_ne.mpr hval, ↓reduceIte] at hbr
    let ts' : ThreadState :=
      { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64,
                exclMon := none, sve := sve' }
    have hms'_raw : ms'_raw = ms.ms.setThread os ts' := hbr
    subst hms'_raw
    have hms_eq : (ms.setThread tid ts').ms = ms.ms.setThread os ts' := by
      simp [GhostMtState.setThread, GhostMtState.osTid, hl]
    have hrb_ts : machineRegsOfThread ts = rb :=
      (machineRegsOfThread_eq_toThreadSingle ms.ms ts).trans hrb
    have hregs' : machineRegsOfThread ts' = { rb with x0 := -Arm64.EAGAIN } := by
      rw [machineRegsOfThread_write_x0 (ts := ts) (ts' := ts') rfl rfl rfl rfl rfl, hrb_ts]
    have hwf' : MtStateWfU (ms.setThread tid ts') :=
      mtStateWfU_setThread_running hwf hl hrun hrun rfl
    have hrr : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    have htn : threadNextU (ms.setThread tid ts') tid = .runnable (pc + 4#64) := by
      rw [threadNextU_eq, GhostMtState.threads_setThread]
      simp [GhostMtState.setThread, GhostMtState.shared, MtState.setThread, hge, ts', hrun, hpc, haw, hrr]
    rw [regsOwnAt_eq]
    refine bupd_step (mtStateAuth_update_setThread_regs (Extra := Extra) (ts' := ts')
        (rb := rb) (rb' := { rb with x0 := -Arm64.EAGAIN }) hl hc hrun hregs' rfl rfl
        (Nat.le_refl _) rfl rfl rfl hmov')
      (R := iprop(codeWord pc svc0WordU ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
        blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
      (entails_of_eq (by ac_rfl)) ?_
    rw [← regsOwnAt_eq]
    refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem
      (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
        regsOwnAt tid { rb with x0 := -Arm64.EAGAIN } ∗ ptsTo32 uaddr dq curVal ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
        ownExclMonAuth ms))
      (entails_of_eq (by ac_rfl)) fun rem' => ?_
    refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms.setThread tid ts')
        rfl (Nat.le_refl _) (exclMonPreserved_setThread (ts' := ts') hts (Or.inl rfl)))
      (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
        regsOwnAt tid { rb with x0 := -Arm64.EAGAIN } ∗ ptsTo32 uaddr dq curVal ∗ erasedTrace ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
        blockedRegsPoolU ms (ms.nextTid - 1)))
      (entails_of_eq (by ac_rfl)) ?_
    rw [← blockedRegsPoolU_setThread_awake (Extra := Extra) (ts' := ts') hts haw haw]
    refine Entails.trans ?_ bupd_intro
    refine Entails.trans ?_ (exists_intro (ms.setThread tid ts'))
    refine mtU_sep_pure_intro_l ⟨hms_eq, ghostMtStepRel_setThread ms tid ts'⟩ ?_
    simp only [show ¬ ((ms.setThread tid ts').nextTid > ms.nextTid) from Nat.lt_irrefl _,
      ↓reduceIte, htn]
    have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
      (ms := ms.setThread tid ts') (tr := tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts'))
      (rem := rem') hwf' hge
    have hwk := wokenRegsPoolU_setThread (Extra := Extra) (ms := ms) (tid := tid) (ts' := ts')
    refine (entails_of_eq (Q := iprop(
        ((ownMtStateAuth (ms.setThread tid ts') ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
          blockedRegsPoolU (ms.setThread tid ts') (ms.nextTid - 1) ∗
          ownExclMonAuth (ms.setThread tid ts')) ∗
         (ptsTo32 uaddr dq curVal ∗ regsOwnAt tid { rb with x0 := -Arm64.EAGAIN })) ∗
        (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans
      (sep_elim_left.trans ?_)
    exact sep_mono hsi
      (sep_emp.mpr.trans (sep_mono
        (emp_sep.mpr.trans (sep_mono true_intro
          (sep_mono .rfl (or_intro_left_trans (mtU_sep_pure_intro_l hval .rfl)))))
        (emp_sep.mpr.trans (sep_mono hwk .rfl))))

/-- CPS helper for `FUTEX_CMP_REQUEUE_PRIVATE` opening invariant `inv N I` with one later credit
    `£ 1`, closing `I` immediately after the atomic check/wake/requeue, and unifying the
    `-EAGAIN` and `woken + requeued` continuations at `pc + 4` with a fresh `£ 1`. -/
theorem wpStop_futex_cmp_requeue_private_inv_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr uaddr2 : BitVec 64}
    {dq : DFrac} {rb : MachineRegs}
    {P I R : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_CMP_REQUEUE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2 : rb.x4 = uaddr2)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hval_nonneg : 0 ≤ (rb.x2.truncate 32).toInt)
    (hval2_nonneg : 0 ≤ (rb.x3.truncate 32).toInt)
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗
          regsOwnAt tid rb ∗ erasedTrace ∗ R))
    (hopen : I ⊢ iprop(∃ v : BitVec 32, ptsTo32 uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)))
    (hcont : ∀ ret : BitVec 64,
      (ret = -Arm64.EAGAIN ∨
        ∃ n : Nat, n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat ∧
          ret = BitVec.ofNat 64 n) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ R) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_inv_lc hsub
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R)) hsplit ?_
  refine (sep_mono hopen .rfl).trans (sep_exists_right.mp.trans (exists_elim fun v => ?_))
  have hperm :
      iprop((ptsTo32 (Extra := Extra) uaddr dq v ∗ (ptsTo32 uaddr dq v -∗ I)) ∗
        (codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R)) =
      iprop((codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
        ptsTo32 uaddr dq v ∗ erasedTrace) ∗ ((ptsTo32 uaddr dq v -∗ I) ∗ R)) := by ac_rfl
  refine wpOneStepModeStop_div_of_tot
    (wpOneStep_futex_cmp_requeue_private (curVal := v) hthreads halign hnr hop
      huaddr huaddr_align huaddr_va huaddr2 huaddr2_align huaddr2_va hval_nonneg hval2_nonneg)
    (R := iprop((ptsTo32 uaddr dq v -∗ I) ∗ R)) (entails_of_eq hperm) fun tn => ?_
  refine Entails.trans ?_ Iris.fupd_intro
  refine (entails_of_eq (Q := iprop(
      ⌜tn = .runnable (pc + 4#64)⌝ ∗
      ((ptsTo32 uaddr dq v -∗ I) ∗ ptsTo32 uaddr dq v) ∗
      (((⌜v ≠ rb.x5.truncate 32⌝ ∗ regsOwnAt tid { rb with x0 := -Arm64.EAGAIN }) ∨
        (⌜v = rb.x5.truncate 32⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) ∗
       (£ 1 : MtIPropFor Extra) ∗ R))) (by ac_rfl)).trans
    (mtU_sep_pure_elim_l fun htn => ?_)
  subst htn; rw [threadContOf_runnable]
  refine (sep_mono (wand_elim_left (P := ptsTo32 uaddr dq v) (Q := I)) .rfl).trans ?_
  refine sep_mono .rfl (sep_or_right.mp.trans (or_elim ?_ ?_))
  · refine (entails_of_eq (Q := iprop(⌜v ≠ rb.x5.truncate 32⌝ ∗
        ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := -Arm64.EAGAIN } ∗ R)))
      (by ac_rfl)).trans (mtU_sep_pure_elim_l fun _ => hcont (-Arm64.EAGAIN) (Or.inl rfl))
  · refine (entails_of_eq (Q := iprop(⌜v = rb.x5.truncate 32⌝ ∗
        ((∃ n : Nat,
            ⌜n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n }) ∗
         (£ 1 : MtIPropFor Extra) ∗ R))) (by ac_rfl)).trans
      (mtU_sep_pure_elim_l fun _ => sep_exists_right.mp.trans (exists_elim fun n => ?_))
    refine (entails_of_eq (Q := iprop(
        ⌜n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat⌝ ∗
        ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } ∗ R)))
      (by ac_rfl)).trans
      (mtU_sep_pure_elim_l fun hn => hcont (BitVec.ofNat 64 n) (Or.inr ⟨n, hn, rfl⟩))

/-! ## 4. Non-Main `SYS_exit` -/

/-- Atomic single-step rule for `SYS_exit` (`93`) on a non-main thread (`tid ≠ mainTid`). -/
theorem wpOneStep_exit_thread {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hne_main : tid ≠ mainTid)
    (hnr : rb.x8 = SYS_EXIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn => iprop(⌜tn = .done⌝)) := by
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr rem hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_ne_main : os ≠ mainTid := fun h => hne_main ((hc.1 tid os ts hl).mpr h)
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      ownTraceChanAuth tr rem ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_EXIT :=
    (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  have hnotLast : ¬ ms.ms.noOtherLiveThreads os := by
    obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.2.1 hge
    obtain ⟨mos, hml⟩ := (GhostMtState.threads_eq_some_iff ms mainTid mts).mp hmts
    have hmos : mos = mainTid := (hc.1 mainTid mos mts hml).mp rfl
    subst hmos
    have hms_main : ms.ms.threads mainTid = some mts := (hc.2.1 mainTid mainTid mts hml hmrun).2.2
    exact fun h => h mainTid mts hos_ne_main.symm hms_main hmrun
  have hcct : ts.clearChildTid = none := hwf.2.2.2.2.1 tid ts hne_main hts
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_valid (Extra := Extra) ms)
    fun ⟨_, hsig⟩ => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let code : BitVec 64 := (ms.toThreadSingle ts).readReg64 Reg.x0 &&& 0xff#64
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os
          { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' } := by
    intro ms'_raw
    simp only [MtSvcStep, MtExitThreadStep, hthreads, hx8, hcct, hnotLast, iff_false,
      Bool.not_eq_true, show (SYS_EXIT == SYS_CLONE) = false from by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, code, MtState.setThread]
    constructor
    · rintro ⟨isLast, sve', hvl, hmp', rfl, hms'⟩
      simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hms'
      exact ⟨sve', hvl, hmp', hms'⟩
    · rintro ⟨sve', hvl, hmp', hms'⟩
      exact ⟨false, sve', hvl, hmp', rfl, by simpa using hms'⟩
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw :=
    ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch hmov ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov, rfl⟩)⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨sve', _, hmov', hms'_raw⟩ := (hsvc_iff ms'_raw).mp
    (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  let ts' : ThreadState :=
    { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
  change ms'_raw = ms.ms.setThread os ts' at hms'_raw
  subst hms'_raw
  have hms_eq : (ms.setThread tid ts').ms = ms.ms.setThread os ts' := by
    simp [GhostMtState.setThread, GhostMtState.osTid, hl]
  have hwf' : MtStateWfU (ms.setThread tid ts') :=
    mtStateWfU_setThread hwf hts hrun rfl (fun _ => hcct) (fun h => absurd h hne_main)
      (hdep := by change ts.sigTrampolineDepth = 0; exact mtStateWfU_sigTrampolineDepth hwf hts)
  have htn : threadNextU (ms.setThread tid ts') tid = .done := by
    have her : (ExecStatus.Exited code == ExecStatus.Running) = false := rfl
    rw [threadNextU_eq, GhostMtState.threads_setThread]
    simp [GhostMtState.setThread, GhostMtState.shared, MtState.setThread, hge, ts', her]
  refine bupd_step (mtStateAuth_update_setThread_same_regs (Extra := Extra) (ts' := ts') hl hc hrun
      (machineRegsOfThread_congr rfl rfl rfl rfl rfl) rfl rfl (Nat.le_refl _) rfl rfl rfl hmov')
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr rem ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem
    (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
      regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms.setThread tid ts')
      rfl (Nat.le_refl _) (exclMonPreserved_setThread (ts' := ts') hts (Or.inl rfl)))
    (R := iprop(ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
      erasedTrace ∗ ownMtStateAuth (ms.setThread tid ts') ∗ codeWord pc svc0WordU ∗
      regsOwnAt tid rb ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) ?_
  rw [← blockedRegsPoolU_setThread_awake (Extra := Extra) (ts' := ts') hts haw rfl]
  have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
    (ms := ms.setThread tid ts') (tr := tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts'))
    (rem := rem') hwf' hge
  have hwk := wokenRegsPoolU_setThread (Extra := Extra) (ms := ms) (tid := tid) (ts' := ts')
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro (ms.setThread tid ts'))
  refine mtU_sep_pure_intro_l ⟨hms_eq, ghostMtStepRel_setThread ms tid ts'⟩ ?_
  simp only [show ¬ ((ms.setThread tid ts').nextTid > ms.nextTid) from Nat.lt_irrefl _,
    ↓reduceIte, htn]
  refine (entails_of_eq (Q := iprop(
      (ownMtStateAuth (ms.setThread tid ts') ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗
       ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
       blockedRegsPoolU (ms.setThread tid ts') (ms.nextTid - 1) ∗
       ownExclMonAuth (ms.setThread tid ts')) ∗
      (codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace))) (by ac_rfl)).trans
    (sep_elim_left.trans ?_)
  refine hsi.trans (sep_emp.mpr.trans (sep_mono .rfl
    (emp_sep.mpr.trans (sep_mono true_intro (sep_emp.mpr.trans (sep_mono hwk .rfl))))))

/-- Mode-polymorphic `wpModeStop` rule for `SYS_exit` (`93`) on a non-main thread. -/
theorem wpModeStop_exit_thread {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hne_main : tid ≠ mainTid)
    (hnr : rb.x8 = SYS_EXIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_of_oneStep_tot
    ((wpOneStep_exit_thread hthreads halign hne_main hnr).trans
      (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  exact pure_elim' fun h => by subst h; rw [threadContOf_done]; exact BI.Affine.affine

/-- Partial-correctness `wpStop` rule for `SYS_exit` (`93`) on a non-main thread. -/
theorem wpStop_exit_thread {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hne_main : tid ≠ mainTid)
    (hnr : rb.x8 = SYS_EXIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_exit_thread (m := .div) hthreads halign hne_main hnr

/-! ## 5. `SYS_exit_group` -/

/-- Mode-polymorphic `SYS_exit_group` (`94`) rule without a spawn-mode premise. -/
theorem wpModeStop_exit_group {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : DFrac}
    {entries : FsPath → Option FsEntry}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hpost : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) tr') :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          erasedTrace) ⊢
      wpModeStop m prog (termStop Φ_exit) tid E pc := by
  rw [codeWord_eq_atTid tid]
  have hwp : wpModeStop (Extra := Extra) m prog (termStop Φ_exit) = wpMode m prog Φ_exit := by
    cases m <;> simp [twpGen_eq, wpGen_eq]
  rw [hwp]
  exact (wpStepMode_exit_group_gen (Extra := Extra) (m := m) (prog := prog)
    (Φ_exit := Φ_exit) (tid := tid) (E := E) (pc := pc) (rb := rb)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    (P_tc := erasedTrace) (W := wpMode m prog Φ_exit)
    hthreads halign hnr
    (fun os ms ms' _ tr rem _ _ hent =>
      (traceChan_erased_bupd (Extra := Extra) tr (mtStepEffects prog ms os ms') rem).trans
        (bupd_mono (mtU_sep_pure_intro_l (hpost ms' _ hent) sep_elim_left)))).trans
    wpStepMode_to_wpMode

/-- Mode-polymorphic `SYS_exit_group` (`94`) rule consuming persistent `multiThreaded`. -/
theorem wpModeStop_exit_group_multi {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : DFrac}
    {entries : FsPath → Option FsEntry}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hpost : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) tr') :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          multiThreaded ∗ erasedTrace) ⊢
      wpModeStop m prog (termStop Φ_exit) tid E pc :=
  (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl sep_elim_right))))).trans
    (wpModeStop_exit_group hthreads halign hnr hpost)

/-- Mode-polymorphic `SYS_exit_group` (`94`) rule consuming `singleThread sdq`. -/
theorem wpModeStop_exit_group_single {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq sdq : DFrac}
    {entries : FsPath → Option FsEntry}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hpost : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) tr') :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          singleThread sdq ∗ erasedTrace) ⊢
      wpModeStop m prog (termStop Φ_exit) tid E pc :=
  (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl sep_elim_right))))).trans
    (wpModeStop_exit_group hthreads halign hnr hpost)

/-- Partial-correctness `SYS_exit_group` (`94`) rule consuming `multiThreaded`. -/
theorem wpStop_exit_group_multi {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : DFrac}
    {entries : FsPath → Option FsEntry}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hpost : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) tr') :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          multiThreaded ∗ erasedTrace) ⊢
      wpStop prog (termStop Φ_exit) tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_exit_group_multi (m := .div) hthreads halign hnr hpost

/-- Partial-correctness `SYS_exit_group` (`94`) rule consuming `singleThread sdq`. -/
theorem wpStop_exit_group_single {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq sdq : DFrac}
    {entries : FsPath → Option FsEntry}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hpost : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) tr') :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          singleThread sdq ∗ erasedTrace) ⊢
      wpStop prog (termStop Φ_exit) tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_exit_group_single (m := .div) hthreads halign hnr hpost

/-! ## 6. First-Worker & Subsequent `SYS_clone` -/

/-- Mode-polymorphic first-thread-spawn `SYS_clone` (`220`) rule, delivering native Slot-13
    `exclMonAt childTid none` to the newly created worker thread (`2 ≤ childTid`) on success,
    and returning an existential OS TID `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`) in parent `X0`. -/
theorem wpModeStop_clone_first {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpModeStop m prog stop tid E (pc + 4#64))) ⊢
      wpModeStop m prog stop tid E pc := by
  rw [codeWord_eq_atTid tid]
  exact (wpStepModeStop_clone_first_excl (Extra := Extra) (m := m) (prog := prog)
    (stop := stop) (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp)
    (sas := sas) (sm := sm) (P_tc := erasedTrace) (Q_tc := erasedTrace)
    (W := wpModeStop m prog stop)
    hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid
    (fun _ _ _ _ => traceChanStep_erased _)).trans wpStepModeStop_to_wpModeStop

/-- Partial-correctness first-thread-spawn `SYS_clone` (`220`) rule. -/
theorem wpStop_clone_first {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_clone_first (m := .div) hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid

/-- Mode-polymorphic subsequent-thread-spawn `SYS_clone` (`220`) rule, taking persistent
    `multiThreaded`, delivering native Slot-13 `exclMonAt childTid none` to the newly created
    worker thread (`2 < childTid`), and returning an existential OS TID `retTid`
    (`2 ≤ retTid < PID_MAX_LIMIT`) in parent `X0`. -/
theorem wpModeStop_clone_next {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpModeStop m prog stop tid E (pc + 4#64))) ⊢
      wpModeStop m prog stop tid E pc := by
  rw [codeWord_eq_atTid tid]
  exact (wpStepModeStop_clone_next_excl (Extra := Extra) (m := m) (prog := prog)
    (stop := stop) (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp)
    (sas := sas) (sm := sm) (P_tc := erasedTrace) (Q_tc := erasedTrace)
    (W := wpModeStop m prog stop)
    hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid
    (fun _ _ _ _ => traceChanStep_erased _)).trans wpStepModeStop_to_wpModeStop

/-- Partial-correctness subsequent-thread-spawn `SYS_clone` (`220`) rule. -/
theorem wpStop_clone_next {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_clone_next (m := .div) hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid

/-- Mode-polymorphic arbitrary-count `SYS_clone` (`220`) rule accepting
    `singleThread (.own 1) ∨ multiThreaded` so one shared thread-spawn specification handles
    the 1st, 2nd, ..., Nth worker uniformly (`2 ≤ childTid` for child; `2 ≤ retTid < PID_MAX_LIMIT`
    in parent `X0`). On success both parent and child receive persistent `multiThreaded`; on failure
    the parent retains `singleThread (.own 1) ∨ multiThreaded`. -/
theorem wpModeStop_clone_any {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpModeStop m prog stop tid E (pc + 4#64))) ⊢
      wpModeStop m prog stop tid E pc := by
  refine (entails_of_eq (Q := iprop(
      (singleThread (.own 1) ∨ multiThreaded) ∗
      (codeWord (Extra := Extra) pc svc0WordU ∗
       regsOwnAt tid rb ∗
       tpidrOwnAt tid dq tp ∗
       ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
       ownMtFrag (atTid tid (fragSigMask sm)) ∗
       erasedTrace ∗
       (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
         (multiThreaded ∗
          regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
          tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
          ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid childTid (fragSigMask sm)) ∗
          ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
          exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
       ((tpidrOwnAt tid dq tp ∗
         ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
         ownMtFrag (atTid tid (fragSigMask sm)) ∗
         erasedTrace ∗
         ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
             multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
          (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
             (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
        wpModeStop m prog stop tid E (pc + 4#64))))) (by ac_rfl)).trans ?_
  refine wand_elim (or_elim (wand_intro ?_) (wand_intro ?_))
  · refine Entails.trans ?_
      (wpModeStop_clone_first (Extra := Extra) (m := m) (prog := prog) (stop := stop)
        (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
        hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid)
    refine (entails_of_eq (Q := iprop(
        codeWord (Extra := Extra) pc svc0WordU ∗
        regsOwnAt tid rb ∗
        tpidrOwnAt tid dq tp ∗
        ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
        ownMtFrag (atTid tid (fragSigMask sm)) ∗
        singleThread (.own 1) ∗
        erasedTrace ∗
        (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
          (multiThreaded ∗
           regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
           tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
           ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
           ownMtFrag (atTid childTid (fragSigMask sm)) ∗
           ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
           exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
        ((tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          erasedTrace ∗
          ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
              multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
           (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
         wpModeStop m prog stop tid E (pc + 4#64)))) (by ac_rfl)).trans ?_
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))))))
    refine wand_mono ?_ .rfl
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))
    refine or_elim or_intro_l ?_
    exact (exists_elim fun err => exists_intro_trans err
      (sep_mono .rfl (sep_mono or_intro_l .rfl))).trans or_intro_r
  · refine Entails.trans ?_
      (wpModeStop_clone_next (Extra := Extra) (m := m) (prog := prog) (stop := stop)
        (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
        hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid)
    refine (entails_of_eq (Q := iprop(
        codeWord (Extra := Extra) pc svc0WordU ∗
        regsOwnAt tid rb ∗
        tpidrOwnAt tid dq tp ∗
        ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
        ownMtFrag (atTid tid (fragSigMask sm)) ∗
        multiThreaded ∗
        erasedTrace ∗
        (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
          (multiThreaded ∗
           regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
           tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
           ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
           ownMtFrag (atTid childTid (fragSigMask sm)) ∗
           ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
           exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
        ((tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          erasedTrace ∗
          ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
              multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
           (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
         wpModeStop m prog stop tid E (pc + 4#64)))) (by ac_rfl)).trans ?_
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono ?_ ?_)))))))
    · refine forall_intro fun childTid => (forall_elim childTid).trans ?_
      exact wand_mono (pure_mono Nat.le_of_lt) .rfl
    · refine wand_mono ?_ .rfl
      refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))
      refine or_elim or_intro_l ?_
      exact (exists_elim fun err => exists_intro_trans err
        (sep_mono .rfl (sep_mono or_intro_r .rfl))).trans or_intro_r

/-- Partial-correctness arbitrary-count `SYS_clone` (`220`) rule accepting
    `singleThread (.own 1) ∨ multiThreaded`. -/
theorem wpStop_clone_any {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard (if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_clone_any (m := .div) hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid

/-! ## 7. `SYS_read` on `stdin` (`fd = 0`) -/

/-- `fragStdin` is a shared Linux OS fragment independent of which thread index embeds it. -/
theorem atTid_fragStdin_eq (t1 t2 : Tid) (bs : List (BitVec 8)) :
    atTid t1 (fragStdin bs) = atTid t2 (fragStdin bs) := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    have hcpu : toThreadCpu (fragStdin bs) = {} := rfl
    simp [hcpu]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem wrapSvcState_eq_of_frozen {s sRaw : Arm64.State}
    (hfrozen : ∀ a, (s.mem.perm a).frozen = true → sRaw.mem.cells a = s.mem.cells a)
    (htp : sRaw.tpidrEl0 = s.tpidrEl0)
    (hic : sRaw.icache = s.icache := by rfl)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    wrapSvcState s sRaw = { sRaw with exclMon := none } := by
  cases sRaw with
  | mk regs vregs sp pc pstate mem tpidr fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
    simp only [wrapSvcState] at *
    subst htp
    subst hic
    subst hcpu
    congr 1
    · cases mem with
      | mk cells =>
        congr 1
        funext a
        split
        · exact (hfrozen a ‹_›).symm
        · rfl
    · funext a
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.2.symm
      · rfl

private theorem canWrite_prefix_local {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.canWrite addr n = true) :
    m.canWrite addr k = true := by
  unfold Mem.canWrite at h ⊢
  exact AtomSep.LinuxMem.allPerm_of_pointwise fun i hi =>
    AtomSep.allPerm_at_offset_core h (Nat.lt_of_lt_of_le hi hle)

private theorem linuxFragPtsTo_append {addr : BitVec 64} {dq : DFrac}
    {bs1 bs2 : List (BitVec 8)} (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    LinuxMemFrag.fragPtsTo addr dq (bs1 ++ bs2) =
      LinuxMemFrag.fragPtsTo addr dq bs1 •
        LinuxMemFrag.fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2 :=
  congrArg toLinuxShared (AtomSep.fragPtsTo_append h)

/-- Atomic single-step rule for `SYS_read` (`63`) on `stdin` (`fd = 0`) into an exclusively
    owned writable byte buffer `fragPtsTo buf (.own 1) oldBuf`, valid in both `.tot` and `.div`. -/
theorem wpOneStep_read_stdin {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc buf : BitVec 64} {rb : MachineRegs}
    {rem oldBuf : List (BitVec 8)} {r : ExclRes}
    (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hbuf : rb.x1 = buf)
    (hcnt_le : rb.x2.toNat ≤ oldBuf.length)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT)
    (hzero : oldBuf = [] → buf.toNat ≤ USER_VA_LIMIT) :
    let chunk := rem.take rb.x2.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdin rem)) ∗
          ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf)) ∗
          exclMonAt tid r ∗
          erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
          ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
          exclMonAt tid none)) := by
  intro chunk
  refine wpOneStepModeStop_tot_intro_running_rem fun ms os ts tr remTr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hos_ms : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ codeWord pc svc0WordU))
    (R := iprop(regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragStdin rem)) ∗
      ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf)) ∗ exclMonAt tid r ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr remTr ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_codeWord_fetchState (Extra := Extra) (prog := prog) hts hpc halign decode_svc0WordU)
    fun hfetch => ?_
  refine pure_have (A := iprop(ownMtStateAuth ms ∗ regsOwnAt tid rb))
    (R := iprop(codeWord pc svc0WordU ∗ ownMtFrag (atTid tid (fragStdin rem)) ∗
      ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf)) ∗ exclMonAt tid r ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr remTr ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_regs_eq (Extra := Extra) (rb := rb) hts)
    fun hrb => ?_
  refine pure_have
    (A := iprop(ownMtStateAuth ms ∗
      ownMtFrag (atTid tid (fragStdin rem) • atTid tid (fragPtsTo buf (.own 1) oldBuf))))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr remTr ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (by rw [ownMtFrag_op]; exact entails_of_eq (by ac_rfl))
    (ownMtStateAuth_frag_agree_full (Extra := Extra) ms _)
    fun hagree => ?_
  obtain ⟨hva, hsig, hmr, _⟩ := hagree
  have hlinBoth : LinuxMemRel arm64VaSlotConfig ms.shared.mem ms.toLinuxOsState
      (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf) := hmr.2.2.1
  obtain ⟨pos, hfd0, hposEq, hq, hdrop⟩ :=
    linuxMemRel_stdin_full (linuxMemRel_mono_left hlinBoth)
  have hptsRel := linuxMemRel_mono_right hlinBoth
  have hlen64 : oldBuf.length ≤ 2 ^ 64 := linuxMemRel_ptsTo_len_le hptsRel
  have hcwFull : ms.shared.mem.canWrite buf oldBuf.length = true :=
    (linuxMemRel_ptsTo_canWrite_full hptsRel).2
  have hvaLe : buf.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
    by_cases hnil : oldBuf = []
    · subst hnil; have h0 := hzero rfl; simp only [List.length_nil] at hcnt_le; omega
    · have hposLen : 0 < oldBuf.length := List.length_pos_iff.mpr hnil
      have hv := AtomSep.va_bound_of_canWriteCore (Nat.le_refl _) hva hposLen hlen64 hcwFull
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      omega
  have hchunkLe : chunk.length ≤ rb.x2.toNat := by
    simp only [chunk, List.length_take]; exact Nat.min_le_left _ _
  have hchunkLeBuf : chunk.length ≤ oldBuf.length := Nat.le_trans hchunkLe hcnt_le
  have hcwChunk : ms.shared.mem.canWrite buf chunk.length = true :=
    canWrite_prefix_local hchunkLeBuf hcwFull
  let s := ms.toThreadSingle ts
  have hx8 : s.readReg64 Reg.x8 = SYS_READ := (readReg64_of_regs_eq hrb Reg.x8).trans hnr
  have hx0_32 : (s.readReg64 Reg.x0).truncate 32 = 0#32 := by
    rw [readReg64_of_regs_eq hrb Reg.x0]; exact hfd
  have hx1 : s.readReg64 Reg.x1 = buf := (readReg64_of_regs_eq hrb Reg.x1).trans hbuf
  have hx2 : s.readReg64 Reg.x2 = rb.x2 := readReg64_of_regs_eq hrb Reg.x2
  have hlk0 : s.os.fs.lookupFd 0#32 = .ok (0#64, stdioStdinFd pos) := by
    have hfd0' : s.os.fs.fds ((0#32 : BitVec 32).zeroExtend 64) = some (stdioStdinFd pos) := hfd0
    obtain ⟨slot, ofd, hsl, _, _, heq⟩ :=
      AtomSep.fs_lookupFdSlot_eq_ok_of_fds (rawFd := 0#32) rfl hfd0'
    unfold FsState.lookupFd
    rw [hsl]
    dsimp only
    rw [heq]
    rfl
  have hstd_iff : ∀ sRaw, Syscall.standard s sRaw ↔ sRaw = Arm64.execRead s := by
    intro sRaw
    unfold Syscall.standard Arm64.Syscall.dispatch
    rw [hx8]
    change Arm64.execReadRel s sRaw ↔ sRaw = Arm64.execRead s
    unfold Arm64.execReadRel AsmCore.execReadRel Arm64.execRead
    simp only [arm64Args, hx0_32, hlk0, stdioStdinFd,
      show (FdKind.stdio == FdKind.devUrandom) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
  have hsvc_red : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ s', evalSvcRel Syscall.standard s s' ∧ ms'_raw = ms.ms.applyThreadSingle os ts s' none true := by
    intro ms'_raw
    unfold MtSvcStep
    rw [hsvc]
    cases prog.threading with
    | singleThread => rfl
    | multiThread =>
      dsimp only
      change (if s.readReg64 Reg.x8 == SYS_CLONE then _ else _) ↔ _
      rw [hx8]
      simp only [show (SYS_READ == SYS_CLONE) = false from by decide,
        show (SYS_READ == SYS_EXIT) = false from by decide,
        show (SYS_READ == SYS_EXIT_GROUP) = false from by decide,
        show (SYS_READ == SYS_GETTID) = false from by decide,
        show (SYS_READ == SYS_SET_TID_ADDRESS) = false from by decide,
        show (SYS_READ == SYS_FUTEX) = false from by decide,
        show (SYS_READ == SYS_TKILL) = false from by decide,
        show (SYS_READ == SYS_TGKILL) = false from by decide,
        show (SYS_READ == SYS_RT_SIGACTION) = false from by decide,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Iff.rfl
  have hnotgt : decide (buf.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  have hmin : min rb.x2.toNat MAX_RW_COUNT = rb.x2.toNat := Nat.min_eq_left hmax
  have hrb_post_eq : ∀ (s' : Arm64.State) (v : BitVec 64),
      s'.regs = ts.regs.write 0#5 v → s'.vregs = ts.vregs → s'.sp = ts.sp →
      s'.pstate = ts.pstate → s'.fpsr = ts.fpsr →
      MachineRegs.ofState s' = { rb with x0 := v } := by
    intro s' v h1 h2 h3 h4 h5
    have hw := MachineRegs.ofState_writeReg64 s Reg.x0 v
    rw [hrb] at hw
    have hsame : MachineRegs.ofState s' = MachineRegs.ofState (s.writeReg64 Reg.x0 v) := by
      simp only [MachineRegs.ofState, CpuState.writeReg64, s, MtState.toThreadSingle,
        h1, h2, h3, h4, h5]
      rfl
    exact hsame.trans hw
  let sRaw := Arm64.execRead s
  have hsRaw_empty : (rem.isEmpty && decide (rb.x2.toNat > 0)) = true →
      sRaw = (s.writeReg64 Reg.x0 0#64).advancePC := fun hempty => by
    dsimp only [sRaw]; unfold Arm64.execRead AsmCore.execRead
    dsimp only [arm64Abi, arm64Args]
    rw [hx0_32, hx1, hx2]
    have hpos' : s.os.fs.stdinPos = pos := hposEq
    have hq' : s.os.fs.stdinQueue = [] := hq
    have hdrop' : s.os.fs.stdin.drop pos = rem := hdrop
    have hcw0 : s.mem.canWrite buf 0 = true := rfl
    simp only [hlk0, stdioStdinFd, FdAccessMode.canRead,
      show (FdKind.stdio == FdKind.oPath) = false from rfl,
      show (FdKind.stdio == FdKind.localDir) = false from rfl,
      show (FdKind.stdio == FdKind.localFile) = false from rfl,
      show (FdKind.stdio == FdKind.memfd) = false from rfl,
      show (FdKind.stdio == FdKind.stdio) = true from rfl,
      hnotgt, hmin, hpos', hdrop', hempty, hq', hcw0,
      Bool.or_true, Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      AsmCore.SyscallResult.retVal]
    rfl
  have hsRaw_nonempty : (rem.isEmpty && decide (rb.x2.toNat > 0)) = false →
      sRaw =
        { (s.writeReg64 Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC with
          mem := s.mem.writeBytes buf chunk
          os := (s.os.setFs ((s.os.fs.setStdinPos (pos + chunk.length)).setFd 0#64
            (some (stdioStdinFd (pos + chunk.length))))).appendTrace
            (TraceEvent.ofStdinBytes chunk) } := fun hne => by
    dsimp only [sRaw]; unfold Arm64.execRead AsmCore.execRead
    dsimp only [arm64Abi, arm64Args]
    rw [hx0_32, hx1, hx2]
    have hpos' : s.os.fs.stdinPos = pos := hposEq
    have hdrop' : s.os.fs.stdin.drop pos = rem := hdrop
    have hcw' : s.mem.canWrite buf chunk.length = true := hcwChunk
    simp only [hlk0, stdioStdinFd, FdAccessMode.canRead,
      show (FdKind.stdio == FdKind.oPath) = false from rfl,
      show (FdKind.stdio == FdKind.localDir) = false from rfl,
      show (FdKind.stdio == FdKind.localFile) = false from rfl,
      show (FdKind.stdio == FdKind.memfd) = false from rfl,
      show (FdKind.stdio == FdKind.stdio) = true from rfl,
      hnotgt, hmin, hpos', hdrop', hne, hcw', chunk,
      Bool.or_true, Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      AsmCore.SyscallResult.retVal]
    rfl
  have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } := by
    cases hempty : (rem.isEmpty && decide (rb.x2.toNat > 0)) with
    | true =>
      rw [hsRaw_empty hempty]
      exact wrapSvcState_eq_of_frozen (fun _ _ => rfl) rfl
    | false =>
      rw [hsRaw_nonempty hempty]
      exact wrapSvcState_eq_of_frozen (AtomSep.LinuxMem.writeBytes_keepsFrozen hcwChunk) rfl
  refine pure_have (A := iprop(ownMtStateAuth ms))
    (R := iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
      ownMtFrag (atTid tid (fragStdin rem)) ∗
      ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf)) ∗ exclMonAt tid r ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr remTr ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl))
    (ownMtStateAuth_movprfxInv (Extra := Extra) ms)
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hex : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw := by
    refine ⟨ms.ms.applyThreadSingle os ts { sRaw with exclMon := none, sve := ts.sve } none true,
      MtStep.exec_svc hge hos_ms hrun haw hfetch hmov ((hsvc_red _).mpr ?_)⟩
    exact ⟨{ sRaw with exclMon := none, sve := ts.sve },
      ⟨sRaw, ts.sve, (hstd_iff sRaw).mpr rfl, rfl, hmov, by rw [hwrap]⟩, rfl⟩
  refine mtU_sep_pure_intro_l hex
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨s', ⟨sRaw0, sve', hsRaw0, _, hmov', hs'_eq⟩, hms'_raw⟩ :=
    (hsvc_red ms'_raw).mp (mtStep_svc_inv hos_ms haw hfetch hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  have hsRaw0_eq : sRaw0 = sRaw := (hstd_iff sRaw0).mp hsRaw0
  subst hsRaw0_eq
  rw [hwrap] at hs'_eq
  subst hs'_eq
  subst hms'_raw
  -- Analyze both branches of `execRead` (`hempty` vs non-empty) uniformly via `s' := { sRaw with exclMon := none, sve := sve' }`.
  let s' : Arm64.State := { sRaw with exclMon := none, sve := sve' }
  let ms' : GhostMtState := ms.applyThreadSingle tid ts s' none true
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' none true :=
    ms_applyThreadSingle_of_lthreads hl
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' none true
  let rb' : MachineRegs := { rb with x0 := BitVec.ofNat 64 chunk.length }
  let oldF : MtMachineFrag :=
    atTid tid (fragRegs rb • (fragStdin rem • fragPtsTo buf (.own 1) oldBuf))
  let newF : MtMachineFrag :=
    atTid tid (fragRegs rb' • (fragStdin (rem.drop chunk.length) •
      fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length)))
  have hs'_props :
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      s'.tpidrEl0 = ts.tpidrEl0 ∧ s'.dit = ts.dit ∧
      s'.exclFails = ts.exclFails ∧ s'.fpcr = ts.fpcr ∧
      s'.os.rlimits = ms.shared.rlimits ∧
      s'.os.sigAltStack = ts.sigAltStack ∧ s'.os.sigMask = ts.sigMask ∧
      s'.os.sigPending = ts.sigPending ∧
      MachineRegs.ofState s' = rb' ∧
      UserVaMapped s'.mem ∧
      s'.icache = ms.shared.icache ∧
      s'.zvaGranule = ms.shared.zvaGranule ∧ s'.cacheLine = ms.shared.cacheLine ∧
      (∀ a, (ms.shared.mem.perm a).frozen = true → s'.mem.cells a = ms.shared.mem.cells a) ∧
      (∀ ffr : LinuxMemFrag,
        LinuxMemRel arm64VaSlotConfig ms.shared.mem ms.toLinuxOsState
          (LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf • ffr)) →
        LinuxMemRel arm64VaSlotConfig s'.mem ms'.toLinuxOsState
          (LinuxMemFrag.fragStdin (rem.drop chunk.length) •
            (LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length) • ffr))) := by
    cases hempty : (rem.isEmpty && decide (rb.x2.toNat > 0)) with
    | true =>
      have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hchunkNil : chunk = [] := by simp [chunk, hremNil]
      have hs'_s : s' = { (s.writeReg64 Reg.x0 0#64).advancePC with exclMon := none, sve := sve' } := by
        simp [s', hsRaw_empty hempty]
      have hos_eq : ms'.toLinuxOsState = ms.toLinuxOsState := by
        rw [toLinuxOsState_applyThreadSingle_os_eq hl hc hrun (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl)
          (by rw [hs'_s]; rfl)]
        rw [hs'_s]; rfl
      refine ⟨by rw [hs'_s]; exact hrun, by rw [hs'_s]; exact congrArg (· + 4#64) hpc,
        by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl,
        by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, ?_,
        by rw [hs'_s]; exact hva, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl,
        fun _ _ => by rw [hs'_s]; rfl, fun ffr hrel => ?_⟩
      · have h0 : BitVec.ofNat 64 chunk.length = 0#64 := by simp [hchunkNil]
        rw [show rb' = { rb with x0 := 0#64 } from by simp [rb', h0]]
        exact hrb_post_eq s' 0#64 (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl)
          (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl)
      · have hs'_mem : s'.mem = ms.shared.mem := by rw [hs'_s]; rfl
        rw [hs'_mem, hos_eq, hchunkNil]
        simpa only [List.length_nil, List.drop_zero, List.nil_append] using hrel
    | false =>
      have hs'_s : s' =
          { (s.writeReg64 Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC with
            mem := s.mem.writeBytes buf chunk
            exclMon := none
            os := (s.os.setFs ((s.os.fs.setStdinPos (pos + chunk.length)).setFd 0#64
              (some (stdioStdinFd (pos + chunk.length))))).appendTrace
              (TraceEvent.ofStdinBytes chunk)
            sve := sve' } := by
        simp [s', hsRaw_nonempty hempty]
      have hos_eq : ms'.toLinuxOsState =
          (ms.toLinuxOsState.setFs ((ms.toLinuxOsState.fs.setStdinPos (pos + chunk.length)).setFd 0#64
            (some (stdioStdinFd (pos + chunk.length))))).appendTrace
            (TraceEvent.ofStdinBytes chunk) := by
        rw [toLinuxOsState_applyThreadSingle_os_eq hl hc hrun (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl)
          (by rw [hs'_s]; rfl)]
        rw [hs'_s]; rfl
      refine ⟨by rw [hs'_s]; exact hrun, by rw [hs'_s]; exact congrArg (· + 4#64) hpc,
        by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl,
        by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl,
        hrb_post_eq s' (BitVec.ofNat 64 chunk.length)
          (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl)
          (by rw [hs'_s]; rfl) (by rw [hs'_s]; rfl),
        by rw [hs'_s]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva buf chunk,
        by rw [hs'_s]; rfl, by rw [hs'_s]; rfl, by rw [hs'_s]; rfl,
        fun a ha => by rw [hs'_s]; exact AtomSep.LinuxMem.writeBytes_keepsFrozen hcwChunk a ha,
        fun ffr hrel => ?_⟩
      have hsplitOld : LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf =
          LinuxMemFrag.fragPtsTo buf (.own 1) (oldBuf.take chunk.length) •
            LinuxMemFrag.fragPtsTo (buf + BitVec.ofNat 64 chunk.length) (.own 1)
              (oldBuf.drop chunk.length) := by
        have hlen_t : (oldBuf.take chunk.length).length = chunk.length := by
          simp [List.length_take, Nat.min_eq_left hchunkLeBuf]
        have hlen_sum : (oldBuf.take chunk.length).length + (oldBuf.drop chunk.length).length ≤ 2 ^ 64 := by
          simp only [List.length_drop, hlen_t]; omega
        conv => lhs; rw [← List.take_append_drop chunk.length oldBuf]
        rw [linuxFragPtsTo_append hlen_sum, hlen_t]
      have hmergeNew : LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length) =
          LinuxMemFrag.fragPtsTo buf (.own 1) chunk •
            LinuxMemFrag.fragPtsTo (buf + BitVec.ofNat 64 chunk.length) (.own 1)
              (oldBuf.drop chunk.length) :=
        linuxFragPtsTo_append (by simp only [List.length_drop]; omega)
      let tailF := LinuxMemFrag.fragPtsTo (buf + BitVec.ofNat 64 chunk.length) (.own 1)
        (oldBuf.drop chunk.length)
      have hrel1 : LinuxMemRel arm64VaSlotConfig ms.shared.mem ms.toLinuxOsState
          (LinuxMemFrag.fragPtsTo buf (.own 1) (oldBuf.take chunk.length) •
            (tailF • (LinuxMemFrag.fragStdin rem • ffr))) := by
        rw [hsplitOld] at hrel
        have heq : LinuxMemFrag.fragStdin rem •
            ((LinuxMemFrag.fragPtsTo buf (.own 1) (oldBuf.take chunk.length) • tailF) • ffr) =
            LinuxMemFrag.fragPtsTo buf (.own 1) (oldBuf.take chunk.length) •
              (tailF • (LinuxMemFrag.fragStdin rem • ffr)) := by
          rw [ORA.assoc (x := LinuxMemFrag.fragStdin rem),
            ORA.comm (x := LinuxMemFrag.fragStdin rem), ← ORA.assoc, ← ORA.assoc]
        exact heq ▸ hrel
      have hrel2 := linuxMemRel_upd_ptsTo_writeBytes (newBs := chunk)
        (by simp [List.length_take, Nat.min_eq_left hchunkLeBuf]) hrel1
      have hrel3 : LinuxMemRel arm64VaSlotConfig (ms.shared.mem.writeBytes buf chunk) ms.toLinuxOsState
          (LinuxMemFrag.fragStdin rem •
            (LinuxMemFrag.fragPtsTo buf (.own 1) chunk • (tailF • ffr))) := by
        have heq : LinuxMemFrag.fragPtsTo buf (.own 1) chunk •
            (tailF • (LinuxMemFrag.fragStdin rem • ffr)) =
            LinuxMemFrag.fragStdin rem •
              (LinuxMemFrag.fragPtsTo buf (.own 1) chunk • (tailF • ffr)) := by
          rw [ORA.assoc (x := tailF), ORA.comm (x := tailF) (y := LinuxMemFrag.fragStdin rem),
            ← ORA.assoc, ORA.assoc (x := LinuxMemFrag.fragPtsTo buf (.own 1) chunk),
            ORA.comm (x := LinuxMemFrag.fragPtsTo buf (.own 1) chunk) (y := LinuxMemFrag.fragStdin rem),
            ← ORA.assoc]
        exact heq ▸ hrel2
      have hdrop' : ms.toLinuxOsState.fs.stdin.drop (pos + chunk.length) = rem.drop chunk.length := by
        rw [← List.drop_drop, hdrop]
      have hrel4 := linuxMemRel_upd_stdin_pos (chunk := chunk) (pos' := pos + chunk.length) hdrop' hrel3
      rw [hos_eq, hmergeNew]
      have hs'_mem : s'.mem = ms.shared.mem.writeBytes buf chunk := by rw [hs'_s]; rfl
      rw [hs'_mem]
      have heq4 : LinuxMemFrag.fragStdin (rem.drop chunk.length) •
          (LinuxMemFrag.fragPtsTo buf (.own 1) chunk • (tailF • ffr)) =
          LinuxMemFrag.fragStdin (rem.drop chunk.length) •
            ((LinuxMemFrag.fragPtsTo buf (.own 1) chunk • tailF) • ffr) := by
        rw [ORA.assoc (x := LinuxMemFrag.fragPtsTo buf (.own 1) chunk)]
      exact heq4 ▸ hrel4
  obtain ⟨hrun', hpc', htp', hdit', hef', hfpcr', hrl', hsas', hsm', hsp', hrb', hva', hic', hzva', hcache', hfrozen', hlinUpd⟩ := hs'_props
  have hupd_st : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag oldF) ⊢
      |==> iprop(ownMtStateAuth ms' ∗ ownMtFrag newF) := by
    refine ownMtStateAuth_frag_update (ms := ms) (ms' := ms') (f := oldF) (f' := newF)
      hva' (mtSigStateInv_applyThreadSingle_sigEq hts hsig hrl' hsm' hsp')
      (fun ff _ _ hmr' => ?_)
      (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
      (fun ff hd => mtDitRel_applyThreadSingle hts hdit' (mtDitRel_mono_right hd))
      (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
      (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr')
      (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h hmov')
      (hhw' := fun ff _ hhw =>
        mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms') (f := oldF) (f' := newF)
          (fun t' => by simp only [oldF, newF, atTid, toThreadCpu]; split <;> rfl)
          (fun t' => by simp only [oldF, newF, atTid, toThreadCpu]; split <;> rfl)
          rfl rfl hzva' hcache'
          (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw)
    refine ⟨fun t' hne => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases heq : t' = tid
      · subst heq
        have hne_old : ((oldF • ff).threads t') ≠ {} := by
          intro h0
          have hr0 := congrArg ThreadCpuFrag.regs h0
          simp only [oldF, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_regs, toThreadCpu, fragRegs, AtomSep.fragRegsCore] at hr0
          change ORA.op (some (Excl.excl (DiscreteVal.mk rb))) (ff.threads t').regs = none at hr0
          exact (exclOptRel_op_some_frame_none (P := fun _ => False) (v := rb)
            (by rw [hr0]; trivial)).2
        obtain ⟨ts0, hts0, hc⟩ := hmr'.1 t' hne_old
        rw [hts] at hts0; cases hts0
        let ts' : ThreadState := {
          regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
          tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
          dit := s'.dit, exclFails := s'.exclFails,
          sve := s'.sve, exclMon := none, status := s'.status,
          sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
          clearChildTid := ts.clearChildTid, futexWait := none,
          sigTrampolineDepth := ts.sigTrampolineDepth }
        refine ⟨ts', by simp [ms', GhostMtState.threads_applyThreadSingle_self, ts'], ?_⟩
        simp only [oldF, newF, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte] at hc ⊢
        have hfr : (ff.threads t').regs = none :=
          (exclOptRel_op_some_frame_none (v := rb) hc.1).1
        have hrb_ts' : machineRegsOfThread ts' = rb' := by
          simpa only [machineRegsOfThread, MachineRegs.ofState, MtState.toThreadSingle, ts'] using hrb'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change ExclOptRel (fun r => machineRegsOfThread ts' = r)
            (ORA.op (some (Excl.excl (DiscreteVal.mk rb'))) (ff.threads t').regs)
          rw [hfr]; exact hrb_ts'
        · rw [show ts'.tpidrEl0 = ts.tpidrEl0 from htp']; exact hc.2.1
        · intro k hk; rw [show ts'.exclFails = ts.exclFails from hef']; exact hc.2.2.1 k hk
        · rw [show ts'.sigAltStack = ts.sigAltStack from hsas']; exact hc.2.2.2.1
        · rw [show ts'.sigMask = ts.sigMask from hsm']; exact hc.2.2.2.2.1
        · rw [show ts'.sigPending = ts.sigPending from hsp']; exact hc.2.2.2.2.2.1
        · exact hc.2.2.2.2.2.2.1
        · exact hc.2.2.2.2.2.2.2
      · have hsame : (newF • ff).threads t' = (oldF • ff).threads t' := by
          simp [newF, oldF, atTid, heq]
        rw [hsame] at hne ⊢
        obtain ⟨ts0, hts0, hc0⟩ := hmr'.1 t' hne
        refine ⟨ts0.invalidateExclMonIfChanged ms.shared.mem s'.mem, ?_,
          threadCpuRel_invalidateExclMonIfChanged hc0⟩
        rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ heq]
        simp [hts0]
    · have hlinOld : (oldF • ff).linux =
          LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf • ff.linux) := by
        simp only [oldF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf)) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id, ← ORA.assoc]
      have hlinNew : (newF • ff).linux =
          LinuxMemFrag.fragStdin (rem.drop chunk.length) •
            (LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length) • ff.linux) := by
        simp only [newF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • (LinuxMemFrag.fragStdin (rem.drop chunk.length) •
          LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id, ← ORA.assoc]
      have hshOld := hmr'.2.1
      rw [hlinOld] at hshOld
      rw [hlinNew]
      exact ⟨hshOld.1, hshOld.2.1, hshOld.2.2⟩
    · have hlinOld : (oldF • ff).linux =
          LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf • ff.linux) := by
        simp only [oldF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • (LinuxMemFrag.fragStdin rem • LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf)) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id, ← ORA.assoc]
      have hlinNew : (newF • ff).linux =
          LinuxMemFrag.fragStdin (rem.drop chunk.length) •
            (LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length) • ff.linux) := by
        simp only [newF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • (LinuxMemFrag.fragStdin (rem.drop chunk.length) •
          LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) • ff.linux = _
        rw [← LinuxMemFrag.unit_eq, UORA.unit_left_id, ← ORA.assoc]
      rw [hlinNew]
      exact hlinUpd ff.linux (hlinOld ▸ hmr'.2.2.1)
    · have hcodeEq : (newF • ff).linux.codeMem = (oldF • ff).linux.codeMem := by
        funext a
        simp only [newF, oldF, atTid_op, MtMachineFrag.op_linux]
        change (({} : LinuxMemFrag) • (LinuxMemFrag.fragStdin (rem.drop chunk.length) •
          LinuxMemFrag.fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))).codeMem a • ff.linux.codeMem a =
          (({} : LinuxMemFrag) • (LinuxMemFrag.fragStdin rem •
            LinuxMemFrag.fragPtsTo buf (.own 1) oldBuf)).codeMem a • ff.linux.codeMem a
        rfl
      have hrxEq : (newF • ff).rxStage = (oldF • ff).rxStage := rfl
      refine ⟨fun a ag hag => ?_, fun a r hr => ?_⟩
      · change 5 ≤ (s'.icache a).rank
        rw [hic']
        exact hmr'.2.2.2.1.1 a ag (hcodeEq ▸ hag)
      · obtain ⟨b, hag, hperm, hlf, hr8, hrank⟩ := hmr'.2.2.2.1.2 a r (hrxEq ▸ hr)
        have hfrz : (ms.shared.mem.perm a).frozen = true := by rw [hperm]; rfl
        have hcell : s'.mem.cells a = ms.shared.mem.cells a := hfrozen' a hfrz
        refine ⟨b, hag, ?_, ?_, ?_, ?_⟩
        · change s'.mem.perm a = some Perm.rx
          simp only [Mem.perm, hcell]; exact hperm
        · change s'.mem.isLazyFree a = false
          simp only [Mem.isLazyFree, hcell]; exact hlf
        · change s'.mem.read8 a = b
          simp only [Mem.read8, hcell]; exact hr8
        · change r.2.val ≤ (s'.icache a).rank
          rw [hic']; exact hrank
    · exact hmr'.2.2.2.2.1
    · exact hmr'.2.2.2.2.2
  have hupd_mon := exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
    (s' := s') (newMon := none) (r := r)
  have hfold_old :
      iprop(regsOwnAt (Extra := Extra) tid rb ∗
            ownMtFrag (atTid tid (fragStdin rem)) ∗
            ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf))) =
      ownMtFrag (Extra := Extra) oldF := by
    simp only [oldF, regsOwnAt_eq, atTid_op, ownMtFrag_op]
  have hunfold_new :
      ownMtFrag (Extra := Extra) newF =
      iprop(regsOwnAt (Extra := Extra) tid rb' ∗
            ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
            ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length)))) := by
    simp only [newF, regsOwnAt_eq, atTid_op, ownMtFrag_op]
  refine bupd_step hupd_st
    (R := iprop(codeWord pc svc0WordU ∗ exclMonAt tid r ∗ erasedTrace ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ ownTraceChanAuth tr remTr ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (by rw [← hfold_old]; exact entails_of_eq (by ac_rfl)) ?_
  rw [hunfold_new]
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) remTr
    (R := iprop(ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
      ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
      ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
      codeWord pc svc0WordU ∗ exclMonAt tid r ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine bupd_step hupd_mon
    (R := iprop(ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) rem' ∗ erasedTrace ∗
      ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
      ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
      ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
      codeWord pc svc0WordU ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1)))
    (entails_of_eq (by ac_rfl)) ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra) (prog := prog)
    (stop := stop) (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := none)
    (invOthers := true) (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) (rem' := rem')
    hwf hge hts hrun haw hrun'
  have hwk := wokenRegsPoolU_applyThreadSingle (Extra := Extra) (ms := ms) (tid := tid)
    (ts := ts) (s' := s') (newMon := none) (invOthers := true)
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnext : ¬ (ms'.nextTid > ms.nextTid) := Nat.lt_irrefl _
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  refine mtU_sep_pure_intro_l ⟨hms_eq, hstep_rel⟩ ?_
  change _ ⊢ iprop(MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) ∗
    (⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗
      regsOwnAt tid rb' ∗
      ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
      ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
      exclMonAt tid none) ∗
    wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
    (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else emp))
  rw [htn, ite_eq_right (fun h => absurd h hnext)]
  refine (entails_of_eq (Q := iprop(
      ((ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' none true)) rem' ∗
        blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms') ∗
       (regsOwnAt tid rb' ∗
        ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
        ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
        exclMonAt tid none)) ∗
      (codeWord pc svc0WordU ∗ erasedTrace))) (by ac_rfl)).trans
    (sep_elim_left.trans ?_)
  refine sep_mono hsi (sep_emp.mpr.trans (sep_mono ?_ ?_))
  · exact emp_sep.mpr.trans (sep_mono (pure_intro rfl) .rfl)
  · exact sep_emp.mpr.trans (sep_mono hwk .rfl)

/-- Mode-polymorphic CPS step rule for `SYS_read` (`63`) on `stdin` (`fd = 0`) into an
    exclusively owned writable byte buffer `fragPtsTo buf (.own 1) oldBuf`. -/
theorem wpModeStop_read_stdin {Extra : Nat → Iris.GFunctor}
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
                        ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf)) ∗
                        exclMonAt tid r ∗
                        erasedTrace ∗ F))
    (hcont :
      let chunk := rem.take rb.x2.toNat
      iprop(regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
            ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
            ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
            exclMonAt tid none ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := F)
    (wpOneStep_read_stdin hsvc halign hnr hfd hbuf hcnt_le hmax hzero)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Partial-correctness CPS step rule for `SYS_read` (`63`) on `stdin` (`fd = 0`) into an
    exclusively owned writable byte buffer `fragPtsTo buf (.own 1) oldBuf`. -/
theorem wpStop_read_stdin {Extra : Nat → Iris.GFunctor}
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
                        ownMtFrag (atTid tid (fragPtsTo buf (.own 1) oldBuf)) ∗
                        exclMonAt tid r ∗
                        erasedTrace ∗ F))
    (hcont :
      let chunk := rem.take rb.x2.toNat
      iprop(regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
            ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
            ownMtFrag (atTid tid (fragPtsTo buf (.own 1) (chunk ++ oldBuf.drop chunk.length))) ∗
            exclMonAt tid none ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_read_stdin (m := .div) hsvc halign hnr hfd hbuf hcnt_le hmax hzero hsplit hcont

/-- Close a running-to-running `ms.setThread tid ts'` transition that updates only `tid`'s
    registers (preserving shared state, `clearChildTid`, `tpidrEl0`, `dit`, and signals). -/
theorem finish_setThread_running_regs {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {ms : GhostMtState} {tid os : Tid} {ts ts' : ThreadState} {rb rb' : MachineRegs}
    {tr : List Arm64.Effect} {Post : GhostMtState → MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts))
    (hrun : ts.status = .Running) (haw : ts.futexWait = none)
    (hrun' : ts'.status = .Running) (haw' : ts'.futexWait = none)
    (hcct : ts'.clearChildTid = ts.clearChildTid)
    (hregs : machineRegsOfThread ts' = rb')
    (htpidr : ts'.tpidrEl0 = ts.tpidrEl0) (hdit : ts'.dit = ts.dit)
    (hexcl : ts'.exclFails.length ≤ ts.exclFails.length)
    (hsas : ts'.sigAltStack = ts.sigAltStack) (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending)
    (hmov : ts'.sve.pendingMovprfx = none)
    (hmon : ts'.exclMon = none ∨ ts'.exclMon = ts.exclMon := by exact Or.inl rfl)
    (hfpcr : ts'.fpcr = ts.fpcr := by rfl)
    (hdep : ts'.sigTrampolineDepth = ts.sigTrampolineDepth := by rfl) :
    iprop(erasedTrace ∗ ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms ∗
          (regsOwnAt tid rb' -∗ Post (ms.setThread tid ts'))) ⊢
      iprop(|==> (∃ ms' : GhostMtState,
        ⌜ms'.ms = ms.ms.setThread os ts' ∧ GhostMtStepRel ms ms' tid⌝ ∗
        MtStateInterpStop prog stop ms'
          (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) ∗
        Post ms' ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
        (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else emp))) := by
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  have hms_eq : (ms.setThread tid ts').ms = ms.ms.setThread os ts' := by
    simp [GhostMtState.setThread, GhostMtState.osTid, hl]
  have hwf' : MtStateWfU (ms.setThread tid ts') :=
    mtStateWfU_setThread_running hwf hl hrun hrun' hcct hdep
  refine (entails_of_eq (Q := iprop(
      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
      (erasedTrace ∗ ownMtStateAuth ms ∗ regsOwnAt tid rb ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
       ownExclMonAuth ms ∗ (regsOwnAt tid rb' -∗ Post (ms.setThread tid ts'))))) (by ac_rfl)).trans
    (sep_exists_right.mp.trans (exists_elim fun rem => ?_))
  rw [regsOwnAt_eq, regsOwnAt_eq]
  refine bupd_step (mtStateAuth_update_setThread_regs (Extra := Extra) (ts' := ts')
      (rb := rb) (rb' := rb') hl hc hrun hregs htpidr hdit hexcl hsas hsm hsp hmov hmon hfpcr)
    (R := iprop(ownTraceChanAuth tr rem ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms ∗
      (ownMtFrag (atTid tid (fragRegs rb')) -∗ Post (ms.setThread tid ts'))))
    (entails_of_eq (by ac_rfl)) ?_
  refine bupd_step_traceChan tr (mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem
    (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ ownMtFrag (atTid tid (fragRegs rb')) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
      ownExclMonAuth ms ∗ (ownMtFrag (atTid tid (fragRegs rb')) -∗ Post (ms.setThread tid ts'))))
    (entails_of_eq (by ac_rfl)) fun rem' => ?_
  refine bupd_step (exclMon_step_ro (Extra := Extra) (ms := ms) (ms' := ms.setThread tid ts')
      rfl (Nat.le_refl _) (exclMonPreserved_setThread (ts' := ts') hts hmon))
    (R := iprop(ownMtStateAuth (ms.setThread tid ts') ∗ ownMtFrag (atTid tid (fragRegs rb')) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ erasedTrace ∗
      ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
      blockedRegsPoolU ms (ms.nextTid - 1) ∗
      (ownMtFrag (atTid tid (fragRegs rb')) -∗ Post (ms.setThread tid ts'))))
    (entails_of_eq (by ac_rfl)) ?_
  rw [← blockedRegsPoolU_setThread_awake (Extra := Extra) (ts' := ts') hts haw haw']
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro (ms.setThread tid ts'))
  refine mtU_sep_pure_intro_l ⟨hms_eq, ghostMtStepRel_setThread ms tid ts'⟩ ?_
  simp only [show ¬ ((ms.setThread tid ts').nextTid > ms.nextTid) from Nat.lt_irrefl _,
    ↓reduceIte]
  have hsi := mtStateInterpStop_intro_running (Extra := Extra) (prog := prog) (stop := stop)
    (ms := ms.setThread tid ts') (tr := tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts'))
    (rem := rem') hwf' hge
  have hwk := wokenRegsPoolU_setThread (Extra := Extra) (ms := ms) (tid := tid) (ts' := ts')
  refine (entails_of_eq (Q := iprop(
      ((ownMtStateAuth (ms.setThread tid ts') ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os ts')) rem' ∗
        blockedRegsPoolU (ms.setThread tid ts') (ms.nextTid - 1) ∗
        ownExclMonAuth (ms.setThread tid ts')) ∗
       ((ownMtFrag (atTid tid (fragRegs rb')) -∗ Post (ms.setThread tid ts')) ∗
        ownMtFrag (atTid tid (fragRegs rb')))) ∗
      erasedTrace)) (by ac_rfl)).trans
    (sep_elim_left.trans ?_)
  exact sep_mono hsi
    (sep_emp.mpr.trans (sep_mono (wand_elim .rfl)
      (emp_sep.mpr.trans (sep_mono hwk .rfl))))

end ProofLib.Arm64.Concurrent.Lib
