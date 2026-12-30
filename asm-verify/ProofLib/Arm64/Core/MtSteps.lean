/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWp
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.ModelSyscallsPpoll
import Iris.BI.DerivedLaws

/-!
# Multi-Threaded ARM64 Iris Atomic Step Rules (`ProofLib.Core.MtSteps`)

- **Layer / Role**: Internal unified Iris step-rule library (`ProofLib:Core`, untrusted).
- **Purpose**: Provides atomic single-step (`wpOneStep`) and CPS (`mtWp`) proof rules on
  `AtomSep.MtIris` for:
  1. Lifting single-threaded `RawStepAt4` contracts into `wpOneStep` (`wpOneStep_of_rawStepAt4`,
     `wpOneStep_of_rawStepAt4_nonSvc`).
  2. Multi-threaded Linux AArch64 syscalls (`wpOneStep_clone` with both child-spawn and
     `-EAGAIN`/`-ENOMEM` failure branches, `wpOneStep_exit_thread` for worker threads,
     `wpOneStep_exit_group`, `wpOneStep_gettid`, `wpOneStep_getpid`, `wpOneStep_set_tid_address`,
     `wpOneStep_futex_wake_private`, `wpOneStep_futex_wake`, `wpOneStep_futex_wake_shared`).
  3. Concurrent LL/SC store-exclusive (`STXR*`/`STLXR*`) on initialized memory with step-indexed
     `▷` failure fuel (`laterFalse`, `wpOneStep_stxr_ptsTo_with_fuel`,
     `wpOneStep_stxr_ptsTo_laterFalse`, `mtWp_step_stxr_ptsTo_with_fuel`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

/-! ## Internal BI & Machine-Relation Helpers -/

private theorem swap3 {A B C : MtIProp} : iprop((A ∗ B) ∗ C) ⊢ iprop((A ∗ C) ∗ B) :=
  Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)

private theorem coPset_empty_subset (E : CoPset) : (∅ : CoPset) ⊆ E :=
  fun _ h => False.elim (CoPset.mem_empty h)

private theorem fupd_empty_mask_intro {E : CoPset} {P : MtIProp} :
    P ⊢ iprop(|={E,∅}=> P) :=
  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
    (fupd_mask_subseteq (E1 := E) (E2 := ∅) (coPset_empty_subset E)) .rfl)).trans
    (fupd_frame_r.trans (fupd_mono Iris.BI.sep_elim_right))

private theorem mtMachineRelProp_mono_right {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelProp ms (a • b)) : MtMachineRelProp ms b :=
  mtMachineRelProp_mono_left (ORA.comm (x := b) (y := a) ▸ h)

private theorem mtStep_not_of_groupExit {ms ms' : MtState} {tid : Tid} {st : ExecStatus}
    (hge : ms.shared.groupExit = some st) (hstep : MtStep Program.pureMem ms tid ms') : False := by
  cases hstep with
  | exec h => rw [hge] at h; cases h
  | exec_svc h => rw [hge] at h; cases h
  | exec_svc_movprfx h => rw [hge] at h; cases h
  | halt_unmapped h => rw [hge] at h; cases h
  | futex_spurious_wake h => rw [hge] at h; cases h
  | futex_deadlock_stutter h => rw [hge] at h; cases h
  | deliver_sig _ h => rw [hge] at h; cases h
  | exec_rt_sigreturn_trampoline _ h => rw [hge] at h; cases h
  | futex_signal_wake _ h => rw [hge] at h; cases h

private theorem mtStep_not_of_none {ms ms' : MtState} {tid : Tid}
    (hts : ms.threads tid = none) (hstep : MtStep Program.pureMem ms tid ms') : False := by
  cases hstep with
  | exec _ h => rw [hts] at h; cases h
  | exec_svc _ h => rw [hts] at h; cases h
  | exec_svc_movprfx _ h => rw [hts] at h; cases h
  | halt_unmapped _ h => rw [hts] at h; cases h
  | futex_spurious_wake _ h => rw [hts] at h; cases h
  | futex_deadlock_stutter _ h => rw [hts] at h; cases h
  | deliver_sig _ _ h => rw [hts] at h; cases h
  | exec_rt_sigreturn_trampoline _ _ h => rw [hts] at h; cases h
  | futex_signal_wake _ _ h => rw [hts] at h; cases h

private theorem mtStep_not_of_not_running {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (hts : ms.threads tid = some ts) (hrun : ts.status ≠ .Running)
    (hstep : MtStep Program.pureMem ms tid ms') : False := by
  cases hstep with
  | exec _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_svc _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_svc_movprfx _ h hr => rw [hts] at h; cases h; exact hrun hr
  | halt_unmapped _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_spurious_wake _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_deadlock_stutter _ h hr => rw [hts] at h; cases h; exact hrun hr
  | deliver_sig _ _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_rt_sigreturn_trampoline _ _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_signal_wake _ _ h hr => rw [hts] at h; cases h; exact hrun hr

private abbrev MtStateWf (ms : GhostMtState) : Prop :=
  2 ≤ ms.nextTid ∧
  ms.threads 0 = none ∧
  (∀ t, ms.nextTid ≤ t → ms.threads t = none) ∧
  (∀ t ts, ms.threads t = some ts → ts.status ≠ .Running → ts.futexWait = none) ∧
  (∀ t ts, t ≠ mainTid → ms.threads t = some ts → ts.clearChildTid = none) ∧
  (ms.shared.groupExit = none → ∃ ts, ms.threads mainTid = some ts ∧ ts.status = .Running) ∧
  GhostMtState.Coupled ms ∧
  (∀ t ts, ms.threads t = some ts → ts.sigTrampolineDepth = 0) ∧
  ms.shared.sharedSigPending = 0#64 ∧
  ms.shared.monoNs = none

private theorem mtStateWf_coupled {ms : GhostMtState} (h : MtStateWf ms) : GhostMtState.Coupled ms :=
  h.2.2.2.2.2.2.1

private theorem mtStateWf_sigTrampolineDepth {ms : GhostMtState} (h : MtStateWf ms) :
    ∀ t ts, ms.threads t = some ts → ts.sigTrampolineDepth = 0 :=
  h.2.2.2.2.2.2.2.1

private theorem mtStateWf_sharedSigPending {ms : GhostMtState} (h : MtStateWf ms) :
    ms.shared.sharedSigPending = 0#64 :=
  h.2.2.2.2.2.2.2.2.1

private theorem mtStateWf_monoNs {ms : GhostMtState} (h : MtStateWf ms) :
    ms.shared.monoNs = none :=
  h.2.2.2.2.2.2.2.2.2

private theorem mtStateWf_isDeliverableSig_false {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hwf : MtStateWf ms) (hsig : MtSigStateInv ms) (hts : ms.threads tid = some ts) (sig : BitVec 32) :
    isDeliverableSig ms.ms ts sig = false := by
  have hsh : ms.ms.shared.sharedSigPending = 0#64 := mtStateWf_sharedSigPending hwf
  have ⟨hmask, habrt⟩ := hsig.2 tid ts hts
  have hdisj : SIGABRT_MASK &&& SIG_UNBLOCKABLE_MASK = 0#64 := by decide
  have hzero : deliverableStdSigs ms.ms ts = 0#64 := by
    unfold deliverableStdSigs effectiveSigMask
    rw [hsh, BitVec.or_zero]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h1 := congrArg (fun v : BitVec 64 => v[i]'hi) hmask
    have h2 := congrArg (fun v : BitVec 64 => v[i]'hi) habrt
    have h3 := congrArg (fun v : BitVec 64 => v[i]'hi) hdisj
    simp [BitVec.getElem_and, BitVec.getElem_not] at h1 h2 h3 ⊢
    cases hpend : ts.sigPending[i] <;> cases hsm : ts.sigMask[i] <;>
      cases ha : SIGABRT_MASK[i] <;> cases hu : SIG_UNBLOCKABLE_MASK[i] <;> simp_all
  simp [isDeliverableSig, hzero]

private theorem mtStateWf_of_U {ms : GhostMtState} (h : MtStateWfU ms) : MtStateWf ms :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, mtStateWfU_coupled h,
    fun _ _ hts => mtStateWfU_sigTrampolineDepth h hts, mtStateWfU_sharedSigPending h, mtStateWfU_monoNs h⟩

private theorem mtStateWfU_of_wf {ms : GhostMtState} {onExit : ProcessOutcome → Prop}
    (h : MtStateWf ms)
    (hlive : match ms.shared.groupExit with
      | none => ∃ t ts, ms.threads t = some ts ∧ ts.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms.ms out ∧ onExit out) :
    MtStateWfU ms := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.1,
    mtStateWf_coupled h, mtStateWf_sigTrampolineDepth h, mtStateWf_sharedSigPending h, mtStateWf_monoNs h⟩
  intro hge
  rw [hge] at hlive
  rcases hlive with ⟨out, ⟨code, hst, _⟩ | ⟨sig, hst, _⟩, _⟩
  · simp [MtState.procStatus, SharedLinuxState.procStatus, hge] at hst
  · simp [MtState.procStatus, SharedLinuxState.procStatus, hge] at hst

private theorem mtStateWf_applyThreadSingle {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {s' : State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    (hwf : MtStateWf ms) (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hmain_run : tid = mainTid → s'.status = .Running) :
    MtStateWf (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
  have hlt : tid < ms.nextTid := by
    by_cases h : tid < ms.nextTid
    · exact h
    · exfalso; rw [hwf.2.2.1 tid (Nat.le_of_not_lt h)] at hts; cases hts
  refine ⟨hwf.1, ?_, fun t ht => ?_, fun t ts' hts' hne_run => ?_, fun t ts' hne hts' => ?_,
    fun hge' => ?_, GhostMtState.coupled_applyThreadSingle (mtStateWf_coupled hwf) hl hrun,
    fun t ts' hts' => ?_,
    (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
    (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne0.symm]
    cases invOthers <;> simp [hwf.2.1]
  · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne]
    cases invOthers <;> simp [hwf.2.2.1 t ht]
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'; rfl
    · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at hts'
      cases invOthers with
      | false => exact hwf.2.2.2.1 t ts' hts' hne_run
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, rfl⟩
        exact hwf.2.2.2.1 t ts0 hprev hne_run
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'
      exact hwf.2.2.2.2.1 t ts hne hts
    · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at hts'
      cases invOthers with
      | false => exact hwf.2.2.2.2.1 t ts' hne hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, rfl⟩
        exact hwf.2.2.2.2.1 t ts0 hne hprev
  · have hge : ms.shared.groupExit = none := by
      unfold GhostMtState.shared GhostMtState.applyThreadSingle MtState.applyThreadSingle at hge'
      cases hst' : s'.status <;> simp [hst'] at hge'
      exact hge'
    obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.1 hge
    by_cases hm : mainTid = tid
    · subst hm
      refine ⟨{ regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
                tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
                dit := s'.dit, exclFails := s'.exclFails,
                sve := s'.sve, exclMon := newMon, status := s'.status,
                sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
                clearChildTid := ts.clearChildTid, futexWait := none,
                sigTrampolineDepth := ts.sigTrampolineDepth },
        GhostMtState.threads_applyThreadSingle_self ms mainTid ts s' newMon invOthers, hmain_run rfl⟩
    · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hm]
      cases invOthers with
      | false => exact ⟨mts, by simp [hmts], hmrun⟩
      | true => exact ⟨mts.invalidateExclMonIfChanged ms.shared.mem s'.mem, by simp [hmts], hmrun⟩
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'
      exact mtStateWf_sigTrampolineDepth hwf t ts hts
    · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at hts'
      cases invOthers with
      | false => exact mtStateWf_sigTrampolineDepth hwf t ts' hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, rfl⟩
        exact mtStateWf_sigTrampolineDepth hwf t ts0 hprev

private abbrev blockedRegOfThread (ms : GhostMtState) (t : Tid) : MtIProp :=
  blockedRegOfThreadU ms t

private theorem blockedRegOfThread_eq (ms : GhostMtState) (t : Tid) :
    blockedRegOfThread ms t =
      match ms.threads t with
      | some ts =>
        if ts.status == .Running && ts.futexWait.isSome then
          ownMtFrag (atTid t (fragRegs (machineRegsOfThread ts)))
        else iprop(emp)
      | none => iprop(emp) :=
  blockedRegOfThreadU_eq ms t

private abbrev blockedRegsPool (ms : GhostMtState) (k : Nat) : MtIProp :=
  blockedRegsPoolU ms (k - 1)

private theorem blockedRegsPool_succ_succ (ms : GhostMtState) (m : Nat) :
    blockedRegsPool ms (m + 2) =
      iprop(blockedRegsPool ms (m + 1) ∗ blockedRegOfThread ms (m + 1)) := by
  change blockedRegsPoolU ms (m + 1) = iprop(blockedRegsPoolU ms m ∗ blockedRegOfThreadU ms (m + 1))
  exact blockedRegsPoolU_succ ms m

private theorem blockedRegsPool_congr {ms1 ms2 : GhostMtState} {k : Nat}
    (h : ∀ t, 1 ≤ t → t < k → blockedRegOfThread ms1 t = blockedRegOfThread ms2 t) :
    blockedRegsPool ms1 k = blockedRegsPool ms2 k :=
  blockedRegsPoolU_congr fun t h1 hle => h t h1 (by omega)

private theorem blockedRegsPool_setThread_awake {ms : GhostMtState} {tid : Tid}
    {ts ts' : ThreadState} (hts : ms.threads tid = some ts)
    (hawake : ts.futexWait = none) (hawake' : ts'.futexWait = none) :
    blockedRegsPool (ms.setThread tid ts') (ms.setThread tid ts').nextTid =
      blockedRegsPool ms ms.nextTid :=
  blockedRegsPoolU_setThread_awake hts hawake hawake'

private theorem blockedRegsPool_applyThreadSingle {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none) :
    blockedRegsPool (ms.applyThreadSingle tid ts s' newMon invOthers)
      (ms.applyThreadSingle tid ts s' newMon invOthers).nextTid =
      blockedRegsPool ms ms.nextTid :=
  blockedRegsPoolU_applyThreadSingle hts hawake

private theorem blockedRegsPool_insert_blocked {ms : GhostMtState} {tid : Tid}
    {ts ts' : ThreadState} {uaddr : BitVec 64} {k : Nat}
    (h1 : 1 ≤ tid) (hlt : tid < k)
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none)
    (hrun' : ts'.status = .Running) (hwait' : ts'.futexWait = some uaddr) :
    iprop(blockedRegsPool ms k ∗ ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts')))) ⊢
      blockedRegsPool (ms.setThread tid ts') k := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ m ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt.mpr h1 hlt)
    | succ m' =>
      rw [blockedRegsPool_succ_succ, blockedRegsPool_succ_succ]
      by_cases heq : m' + 1 = tid
      · subst heq
        have hpre_eq : blockedRegsPool ms (m' + 1) = blockedRegsPool (ms.setThread (m' + 1) ts') (m' + 1) :=
          blockedRegsPool_congr fun t _ hlt' => by
            rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
            have hne : t ≠ m' + 1 := Nat.ne_of_lt hlt'
            simp [GhostMtState.threads_setThread, hne]
        have hcur_ms : blockedRegOfThread ms (m' + 1) = iprop(emp) := by
          rw [blockedRegOfThread_eq, hts]; simp [hawake]
        have hcur_ms' : blockedRegOfThread (ms.setThread (m' + 1) ts') (m' + 1) =
            ownMtFrag (atTid (m' + 1) (fragRegs (machineRegsOfThread ts'))) := by
          rw [blockedRegOfThread_eq]
          have hbe : (ExecStatus.Running == ExecStatus.Running) = true := rfl
          simp [GhostMtState.threads_setThread, hrun', hwait', hbe]
        rw [hcur_ms, hcur_ms', hpre_eq]
        exact Iris.BI.sep_mono Iris.BI.sep_emp.mp .rfl
      · have hlt' : tid < m' + 1 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm heq)
        have hlast : blockedRegOfThread (ms.setThread tid ts') (m' + 1) =
            blockedRegOfThread ms (m' + 1) := by
          rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
          simp [GhostMtState.threads_setThread, heq]
        rw [hlast]
        exact swap3.trans (Iris.BI.sep_mono (ih hlt') .rfl)

private abbrev wokenRegOfThread (ms ms' : GhostMtState) (tid t : Tid) : MtIProp :=
  wokenRegOfThreadU ms ms' tid t

private theorem wokenRegOfThread_eq (ms ms' : GhostMtState) (tid t : Tid) :
    wokenRegOfThread ms ms' tid t =
      if t = tid then iprop(emp)
      else match ms.threads t, ms'.threads t with
        | some ts, some ts' =>
          if ts.status == .Running && ts.futexWait.isSome &&
             ts'.status == .Running && ts'.futexWait.isNone then
            ownMtFrag (atTid t (fragRegs (machineRegsOfThread ts')))
          else iprop(emp)
        | _, _ => iprop(emp) :=
  wokenRegOfThreadU_eq ms ms' tid t

private abbrev wokenRegsPool (ms ms' : GhostMtState) (tid k : Nat) : MtIProp :=
  wokenRegsPoolU ms ms' tid (k - 1)

private theorem wokenRegsPool_succ_succ (ms ms' : GhostMtState) (tid m : Nat) :
    wokenRegsPool ms ms' tid (m + 2) =
      iprop(wokenRegsPool ms ms' tid (m + 1) ∗ wokenRegOfThread ms ms' tid (m + 1)) := by
  change wokenRegsPoolU ms ms' tid (m + 1) =
    iprop(wokenRegsPoolU ms ms' tid m ∗ wokenRegOfThreadU ms ms' tid (m + 1))
  exact wokenRegsPoolU_succ ms ms' tid m

private theorem wokenRegsPool_trivial {ms ms' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t < k → t ≠ tid → wokenRegOfThread ms ms' tid t = iprop(emp)) :
    (iprop(emp) : MtIProp) ⊢ wokenRegsPool ms ms' tid k :=
  wokenRegsPoolU_trivial fun t h1 hle hne => h t h1 (by omega) hne

private theorem wokenRegsPool_setThread {ms : GhostMtState} {tid : Tid} {ts' : ThreadState} :
    (iprop(emp) : MtIProp) ⊢ wokenRegsPool ms (ms.setThread tid ts') tid ms.nextTid := by
  refine wokenRegsPool_trivial fun t _ _ hne => ?_
  rw [wokenRegOfThread_eq]
  simp only [hne, GhostMtState.threads_setThread, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  cases ms.threads t with
  | none => rfl
  | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]

private abbrev threadNext := threadNextU
private theorem threadNext_eq (ms' : GhostMtState) (tid : Tid) :
    threadNext ms' tid =
      if ms'.shared.groupExit.isSome then .done
      else match ms'.threads tid with
        | some ts' =>
          if ts'.status == .Running then
            match ts'.futexWait with
            | none => .runnable ts'.pc
            | some _ => .blocked ts'.pc (machineRegsOfThread ts')
          else .done
        | none => .done :=
  threadNextU_eq ms' tid

private def threadNextPc (ms' : GhostMtState) (tid : Tid) : Option (BitVec 64) :=
  if ms'.shared.groupExit.isSome then none
  else match ms'.threads tid with
    | some ts' => if ts'.status == .Running then some ts'.pc else none
    | none => none

private theorem threadNextPc_eq (ms' : GhostMtState) (tid : Tid) :
    threadNextPc ms' tid =
      if ms'.shared.groupExit.isSome then none
      else match ms'.threads tid with
        | some ts' => if ts'.status == .Running then some ts'.pc else none
        | none => none := by
  unfold threadNextPc; rfl

private def threadCont (_ : Tid → CoPset → BitVec 64 → MtIProp)
    (_ : GhostMtState) (_ : Tid) (_ : CoPset) : MtIProp :=
  iprop(⌜False⌝)

private def MtStateInterp (onExit : ProcessOutcome → Prop) (ms : GhostMtState) : MtIProp :=
  iprop(ownMtStateAuth ms ∗
    ⌜MtStateWf ms⌝ ∗
    ⌜match ms.shared.groupExit with
     | none => ∃ t ts, ms.threads t = some ts ∧ ts.status = .Running
     | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms.ms out ∧ onExit out⌝ ∗
    (if ms.shared.groupExit.isNone then blockedRegsPool ms ms.nextTid else iprop(emp)))

private theorem mtStateInterp_eq (onExit : ProcessOutcome → Prop) (ms : GhostMtState) :
    MtStateInterp onExit ms =
      iprop(ownMtStateAuth ms ∗
        ⌜MtStateWf ms⌝ ∗
        ⌜match ms.shared.groupExit with
         | none => ∃ t ts, ms.threads t = some ts ∧ ts.status = .Running
         | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms.ms out ∧ onExit out⌝ ∗
        (if ms.shared.groupExit.isNone then blockedRegsPool ms ms.nextTid else iprop(emp))) := by
  unfold MtStateInterp; rfl

private theorem mtStateInterp_intro {onExit : ProcessOutcome → Prop} {ms : GhostMtState}
    (hwf : MtStateWf ms)
    (hlive : match ms.shared.groupExit with
      | none => ∃ t ts, ms.threads t = some ts ∧ ts.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms.ms out ∧ onExit out) :
    iprop(ownMtStateAuth ms ∗ (if ms.shared.groupExit.isNone then blockedRegsPool ms ms.nextTid else iprop(emp))) ⊢
      MtStateInterp onExit ms := by
  unfold MtStateInterp
  exact Iris.BI.sep_mono .rfl (mt_sep_pure_intro_l hwf (mt_sep_pure_intro_l hlive .rfl))

/-- Pure side-condition certifying how Slot-13 `ownExclMonAuth` evolves across a non-spawning step. -/
private def ExclMonStepOk (ms ms' : GhostMtState) (tid : Tid) : Prop :=
  ms'.shared.groupExit.isSome ∨
  (ms'.shared.mem = ms.shared.mem ∧ ExclMonPreservedOrCleared ms ms') ∨
  (∃ ts s' newMon invOthers,
    ms' = ms.applyThreadSingle tid ts s' newMon invOthers ∧
    (invOthers = false → s'.mem = ms.shared.mem))

private theorem exclMonPreservedOrCleared_setThread {ms : GhostMtState} {tid : Tid} {ts' : ThreadState}
    (hnone : ts'.exclMon = none) :
    ExclMonPreservedOrCleared ms (ms.setThread tid ts') := by
  intro t ts0 ht0
  rw [GhostMtState.threads_setThread] at ht0
  by_cases h : t = tid
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
    subst ht0; exact Or.inl hnone
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
    exact Or.inr ⟨ts0, ht0, rfl⟩

private theorem exclMonPreservedOrCleared_exitThread {ms : GhostMtState} {tid : Tid} {ts' : ThreadState}
    {groupExit' : Option ExecStatus} (hnone : ts'.exclMon = none) :
    ExclMonPreservedOrCleared ms (ms.exitThread tid ts' ms.shared.mem false groupExit') := by
  intro t ts0 ht0
  unfold GhostMtState.threads GhostMtState.exitThread at ht0
  simp only [Bool.false_eq_true, ↓reduceIte] at ht0
  by_cases h : t = tid
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at ht0
    subst ht0; exact Or.inl hnone
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
    exact Or.inr ⟨ts0, ht0, rfl⟩

private theorem exclMonPreservedOrCleared_wakeThreads {ms : GhostMtState} {tid : Tid}
    {parentTs : ThreadState} {woken : List Tid} {wokenSves : Tid → SveState}
    (hnone : parentTs.exclMon = none) :
    ExclMonPreservedOrCleared ms (ms.wakeThreads tid parentTs woken wokenSves) := by
  intro t ts0 ht0
  unfold GhostMtState.threads GhostMtState.wakeThreads at ht0
  by_cases h : t = tid
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at ht0
    subst ht0; exact Or.inl hnone
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
    cases hl : ms.lthreads t with
    | none => simp only [hl] at ht0; cases ht0
    | some p =>
      rcases p with ⟨o, wts⟩
      simp only [hl] at ht0
      split at ht0
      · simp only [Option.map_some, Option.some.injEq] at ht0
        subst ht0; exact Or.inl rfl
      · simp only [Option.map_some, Option.some.injEq] at ht0
        subst ht0; exact Or.inr ⟨wts, by simp [GhostMtState.threads, hl], rfl⟩

private theorem exclMon_step_of_ok {ms ms' : GhostMtState} {tid : Tid} {r : ExclRes}
    (hok : ExclMonStepOk ms ms' tid) (hnospawn : ms'.nextTid = ms.nextTid)
    (hge' : ms'.shared.groupExit = none) :
    iprop(ownExclMonAuth (Extra := DefaultExtra) ms ∗ exclMonAt tid r) ⊢
      |==> iprop(ownExclMonAuth ms' ∗ (∃ r' : ExclRes, exclMonAt tid r')) := by
  rcases hok with hsome | ⟨hmem, hmon⟩ | ⟨ts, s', newMon, invOthers, hms', hmem⟩
  · rw [hge'] at hsome; cases hsome
  · exact (Iris.BI.sep_mono (exclMon_step_ro hmem (Nat.le_of_eq hnospawn.symm) hmon)
      (Iris.BI.exists_intro r)).trans Iris.bupd_frame_right
  · subst hms'
    exact (exclMon_step_apply hmem).trans
      (Iris.BIUpdate.mono (Iris.BI.sep_mono .rfl (Iris.BI.exists_intro none)))

/-- General skeleton for proving `Pre ⊢ wpOneStepMt onExit tid E pc Post` directly on top of
    `MtWpUnified.wpOneStepModeStop_div_intro_running` (handling `ownSpawnAuth`, `erasedTrace`,
    and Slot-13 `ownExclMonAuth` / `exclMonAt` automatically for all non-spawning steps). -/
private theorem wpOneStepMt_intro_running {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Pre : MtIProp} {Post : ThreadNextU → MtIProp}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      MtStateWf ms →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
        iprop(⌜∃ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw⌝ ∗
              ∀ ms'_raw : MtState, ⌜MtStep Program.pureMem ms.ms os ms'_raw⌝ -∗
                ▷ |==> (∃ ms' : GhostMtState,
                        ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid⌝ ∗
                        MtStateInterp onExit ms' ∗
                        Post (threadNext ms' tid) ∗
                        wokenRegsPool ms ms' tid ms.nextTid ∗
                        (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                         else threadCont (mtWp onExit) ms' ms.nextTid ⊤)))) :
    Pre ⊢ wpOneStepMt onExit tid E pc Post := by
  rw [wpOneStepMt_eq]
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_exists_left (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun r => ?_)
  refine wpOneStepModeStop_div_intro_running fun ms os ts tr hwf hge hl hrun hpc hawake => ?_
  have hre_in :
      iprop(((Pre ∗ erasedTrace) ∗ exclMonAt tid r) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop((Pre ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
               (ownExclMonAuth ms ∗ exclMonAt tid r))) := by
    change iprop(((Pre ∗ erasedTrace) ∗ exclMonAt tid r) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPool ms ms.nextTid ∗ ownExclMonAuth ms) ⊢ _
    have hperm : ∀ P Er Ex A Sp Tr Bp Em : MtIProp,
        iprop(((P ∗ Er) ∗ Ex) ∗ A ∗ Sp ∗ Tr ∗ Bp ∗ Em) ⊢
          iprop((P ∗ A ∗ Bp) ∗ (Sp ∗ (Er ∗ Tr) ∗ (Em ∗ Ex))) := fun P Er Ex A Sp Tr Bp Em => by
      have hsw : ∀ X Y Z : MtIProp, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
        Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
      calc iprop(((P ∗ Er) ∗ Ex) ∗ A ∗ Sp ∗ Tr ∗ Bp ∗ Em)
          ⊢ iprop((P ∗ (Er ∗ Ex)) ∗ (A ∗ (Sp ∗ (Tr ∗ (Bp ∗ Em))))) :=
              Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
        _ ⊢ iprop(P ∗ (A ∗ ((Er ∗ Ex) ∗ (Sp ∗ (Tr ∗ (Bp ∗ Em)))))) :=
              Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (hsw _ _ _))
        _ ⊢ iprop(P ∗ (A ∗ (Bp ∗ ((Er ∗ Ex) ∗ (Sp ∗ (Tr ∗ Em)))))) := by
              refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
              have hbp : iprop(Sp ∗ Tr ∗ Bp ∗ Em) ⊢ iprop(Bp ∗ Sp ∗ Tr ∗ Em) :=
                (Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _)
              exact (Iris.BI.sep_mono .rfl hbp).trans (hsw _ _ _)
        _ ⊢ iprop((P ∗ A ∗ Bp) ∗ ((Er ∗ Ex) ∗ (Sp ∗ (Tr ∗ Em)))) :=
              (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
        _ ⊢ iprop((P ∗ A ∗ Bp) ∗ (Sp ∗ (Er ∗ Tr) ∗ (Em ∗ Ex))) := by
              refine Iris.BI.sep_mono .rfl ?_
              calc iprop((Er ∗ Ex) ∗ (Sp ∗ (Tr ∗ Em)))
                  ⊢ iprop(Sp ∗ ((Er ∗ Ex) ∗ (Tr ∗ Em))) := hsw _ _ _
                _ ⊢ iprop(Sp ∗ (Er ∗ (Ex ∗ (Tr ∗ Em)))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
                _ ⊢ iprop(Sp ∗ (Er ∗ (Tr ∗ (Ex ∗ Em)))) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _))
                _ ⊢ iprop(Sp ∗ ((Er ∗ Tr) ∗ (Ex ∗ Em))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
                _ ⊢ iprop(Sp ∗ (Er ∗ Tr) ∗ (Em ∗ Ex)) :=
                      Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
    exact hperm _ _ _ _ _ _ _ _
  refine hre_in.trans ?_
  refine (Iris.BI.sep_mono (hstep ms os ts (mtStateWf_of_U hwf) hge hl hrun hpc hawake) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hstep_ms' :
      iprop((∀ ms'_raw : MtState, ⌜MtStep Program.pureMem ms.ms os ms'_raw⌝ -∗
              ▷ |==> (∃ ms' : GhostMtState,
                      ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid⌝ ∗
                      MtStateInterp onExit ms' ∗
                      Post (threadNext ms' tid) ∗
                      wokenRegsPool ms ms' tid ms.nextTid ∗
                      (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                       else threadCont (mtWp onExit) ms' ms.nextTid ⊤))) ∗
            (ownSpawnAuth (mtIsMultiThreaded ms) ∗
             (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
             (ownExclMonAuth ms ∗ exclMonAt tid r))) ⊢
        ▷ |==> iprop((∃ ms' : GhostMtState,
                      ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid⌝ ∗
                      MtStateInterp onExit ms' ∗
                      Post (threadNext ms' tid) ∗
                      wokenRegsPool ms ms' tid ms.nextTid ∗
                      (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                       else threadCont (mtWp onExit) ms' ms.nextTid ⊤)) ∗
                     (ownSpawnAuth (mtIsMultiThreaded ms) ∗
                      (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
                      (ownExclMonAuth ms ∗ exclMonAt tid r))) := by
    have h1 :
        iprop(∀ ms'_raw : MtState, ⌜MtStep Program.pureMem ms.ms os ms'_raw⌝ -∗
                ▷ |==> (∃ ms' : GhostMtState,
                        ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid⌝ ∗
                        MtStateInterp onExit ms' ∗
                        Post (threadNext ms' tid) ∗
                        wokenRegsPool ms ms' tid ms.nextTid ∗
                        (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                         else threadCont (mtWp onExit) ms' ms.nextTid ⊤))) ⊢
          ▷ |==> iprop(∃ ms' : GhostMtState,
                       ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid⌝ ∗
                       MtStateInterp onExit ms' ∗
                       Post (threadNext ms' tid) ∗
                       wokenRegsPool ms ms' tid ms.nextTid ∗
                       (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                        else threadCont (mtWp onExit) ms' ms.nextTid ⊤)) :=
      (Iris.BI.forall_elim (PROP := MtIProp) ms'_raw).trans
        (Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hmt)).trans (Iris.BI.wand_elim .rfl)))
    refine (Iris.BI.sep_mono h1 Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
    exact Iris.bupd_frame_right
  refine hstep_ms'.trans (Iris.BI.later_mono ?_)
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  refine (Iris.BI.sep_exists_right (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun ms' => ?_)
  refine Iris.BI.sep_assoc.mp.trans (mt_sep_pure_elim_l fun ⟨hms'_eq, hrel_g, hexcl_ok⟩ => ?_)
  by_cases hnt : ms'.nextTid = ms.nextTid
  · simp only [hnt, ↓reduceIte]
    have hmulti_eq : mtIsMultiThreaded ms' = mtIsMultiThreaded ms := by
      simp [mtIsMultiThreaded, hnt]
    rw [mtStateInterp_eq]
    have hunpack' :
        iprop((ownMtStateAuth ms' ∗ ⌜MtStateWf ms'⌝ ∗
               ⌜match ms'.shared.groupExit with
                | none => ∃ t ts, ms'.threads t = some ts ∧ ts.status = .Running
                | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms'.ms out ∧ onExit out⌝ ∗
               (if ms'.shared.groupExit.isNone then blockedRegsPool ms' ms'.nextTid else iprop(emp))) ∗
              (Post (threadNextU ms' tid) ∗ wokenRegsPool ms ms' tid ms.nextTid ∗ iprop(emp)) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
               (ownExclMonAuth ms ∗ exclMonAt tid r))) ⊢
          iprop(⌜MtStateWf ms'⌝ ∗
                ⌜match ms'.shared.groupExit with
                 | none => ∃ t ts, ms'.threads t = some ts ∧ ts.status = .Running
                 | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms'.ms out ∧ onExit out⌝ ∗
                (ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                 (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
                 (if ms'.shared.groupExit.isNone then blockedRegsPoolU ms' (ms'.nextTid - 1) else iprop(emp)) ∗
                 (ownExclMonAuth ms ∗ exclMonAt tid r) ∗
                 Post (threadNextU ms' tid) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1))) := by
      have hre : ∀ A Φ1 Φ2 Bp Po Wk Sp Tr Em : MtIProp,
          iprop((A ∗ Φ1 ∗ Φ2 ∗ Bp) ∗ (Po ∗ Wk ∗ emp) ∗ (Sp ∗ Tr ∗ Em)) ⊢
            iprop(Φ1 ∗ Φ2 ∗ (A ∗ Sp ∗ Tr ∗ Bp ∗ Em ∗ Po ∗ Wk)) := fun A Φ1 Φ2 Bp Po Wk Sp Tr Em => by
        have hsw : ∀ X Y Z : MtIProp, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
          Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp) .rfl)).trans ?_
        have h1 : iprop(A ∗ Φ1 ∗ Φ2 ∗ Bp) ⊢ iprop((Φ1 ∗ Φ2) ∗ (A ∗ Bp)) := by
          calc iprop(A ∗ Φ1 ∗ Φ2 ∗ Bp)
              ⊢ iprop(Φ1 ∗ A ∗ Φ2 ∗ Bp) := hsw _ _ _
            _ ⊢ iprop(Φ1 ∗ Φ2 ∗ A ∗ Bp) := Iris.BI.sep_mono .rfl (hsw _ _ _)
            _ ⊢ iprop((Φ1 ∗ Φ2) ∗ (A ∗ Bp)) := Iris.BI.sep_assoc.mpr
        refine (Iris.BI.sep_mono h1 .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
        calc iprop((A ∗ Bp) ∗ (Po ∗ Wk) ∗ (Sp ∗ (Tr ∗ Em)))
            ⊢ iprop((A ∗ Bp) ∗ ((Sp ∗ (Tr ∗ Em)) ∗ (Po ∗ Wk))) :=
                Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
          _ ⊢ iprop(A ∗ (Bp ∗ (Sp ∗ (Tr ∗ (Em ∗ (Po ∗ Wk)))))) := by
                refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
                exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
          _ ⊢ iprop(A ∗ Sp ∗ Tr ∗ Bp ∗ Em ∗ Po ∗ Wk) :=
                Iris.BI.sep_mono .rfl ((hsw _ _ _).trans (Iris.BI.sep_mono .rfl (hsw _ _ _)))
      exact hre _ _ _ _ _ _ _ _ _
    have hregroup :
        iprop((MtStateInterp onExit ms' ∗ Post (threadNext ms' tid) ∗
               wokenRegsPool ms ms' tid ms.nextTid ∗ iprop(emp)) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
               (ownExclMonAuth ms ∗ exclMonAt tid r))) ⊢
          iprop(MtStateInterp onExit ms' ∗
                (Post (threadNextU ms' tid) ∗ wokenRegsPool ms ms' tid ms.nextTid ∗ iprop(emp)) ∗
                (ownSpawnAuth (mtIsMultiThreaded ms) ∗
                 (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
                 (ownExclMonAuth ms ∗ exclMonAt tid r))) :=
      Iris.BI.sep_assoc.mp
    refine (hregroup.trans (by rw [mtStateInterp_eq]; exact hunpack')).trans
      (mt_sep_pure_elim_l fun hwf' => mt_sep_pure_elim_l fun hlive' => ?_)
    have hwfU' : MtStateWfU ms' := mtStateWfU_of_wf hwf' hlive'
    have hterm' : ms'.procStatus = .Running ∨
        termStop (exitedOnly onExit) ms'.ms (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) := by
      cases hge' : ms'.shared.groupExit with
      | none => exact Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge'])
      | some st =>
        rw [hge'] at hlive'
        rcases hlive' with ⟨out, hto, hex⟩
        exact Or.inr ⟨.exited out, Or.inl ⟨out, hto, rfl⟩, hex⟩
    have hbupd_tr :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem))
          iprop(|==> (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem')) := by
      have htc := traceChanStep_erased (Extra := DefaultExtra) (mtStepEffects Program.pureMem ms.ms os ms'_raw)
      rw [traceChanStep_eq] at htc
      exact (Iris.BI.sep_exists_left (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun rem =>
        (Iris.BI.sep_comm.mp.trans (htc tr rem)).trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))
    have hbupd_em :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownExclMonAuth ms ∗ exclMonAt tid r)
          iprop(|==> ((if ms'.shared.groupExit.isNone then ownExclMonAuth ms' else iprop(emp)) ∗
                      (∃ r' : ExclRes, exclMonAt tid r'))) := by
      cases hge' : ms'.shared.groupExit with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        exact exclMon_step_of_ok hexcl_ok hnt hge'
      | some _ =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        exact (Iris.BI.sep_elim_right.trans ((Iris.BI.exists_intro r).trans Iris.BI.emp_sep.mpr)).trans
          Iris.BIUpdate.intro
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hbupd_tr
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hbupd_em .rfl))))).trans ?_
    have hcomb : ∀ A Sp Tr Bp Em Po Wk : MtIProp,
        iprop(A ∗ Sp ∗ (|==> Tr) ∗ Bp ∗ (|==> Em) ∗ Po ∗ Wk) ⊢
          |==> iprop(A ∗ Sp ∗ Tr ∗ Bp ∗ Em ∗ Po ∗ Wk) := fun A Sp Tr Bp Em Po Wk => by
      have h1 : iprop((|==> Em) ∗ Po ∗ Wk) ⊢ |==> iprop(Em ∗ Po ∗ Wk) := Iris.bupd_frame_right
      have h2 : iprop(Bp ∗ (|==> Em) ∗ Po ∗ Wk) ⊢ |==> iprop(Bp ∗ Em ∗ Po ∗ Wk) :=
        (Iris.BI.sep_mono .rfl h1).trans Iris.bupd_frame_left
      have h3 : iprop((|==> Tr) ∗ Bp ∗ (|==> Em) ∗ Po ∗ Wk) ⊢ |==> iprop(Tr ∗ Bp ∗ Em ∗ Po ∗ Wk) :=
        ((Iris.BI.sep_mono .rfl h2).trans Iris.bupd_frame_right).trans
          ((Iris.BIUpdate.mono Iris.bupd_frame_left).trans Iris.BIUpdate.trans)
      exact (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl h3).trans Iris.bupd_frame_left)).trans
        Iris.bupd_frame_left
    refine (hcomb _ _ _ _ _ _ _).trans (Iris.BIUpdate.mono ?_)
    rw [← hmulti_eq]
    have hpack_out :
        iprop(ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms') ∗
              (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
              (if ms'.shared.groupExit.isNone then blockedRegsPoolU ms' (ms'.nextTid - 1) else iprop(emp)) ∗
              ((if ms'.shared.groupExit.isNone then ownExclMonAuth ms' else iprop(emp)) ∗
               (∃ r' : ExclRes, exclMonAt tid r')) ∗
              Post (threadNextU ms' tid) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ⊢
          iprop((ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms') ∗
                 (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
                 (if ms'.shared.groupExit.isNone then blockedRegsPoolU ms' (ms'.nextTid - 1) else iprop(emp)) ∗
                 (if ms'.shared.groupExit.isNone then ownExclMonAuth ms' else iprop(emp))) ∗
                ((∃ r' : ExclRes, exclMonAt tid r') ∗ Post (threadNextU ms' tid)) ∗
                wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗ iprop(emp)) := by
      have hre : ∀ A Sp Tr Bp Em Ex Po Wk : MtIProp,
          iprop(A ∗ Sp ∗ Tr ∗ Bp ∗ (Em ∗ Ex) ∗ Po ∗ Wk) ⊢
            iprop((A ∗ Sp ∗ Tr ∗ Bp ∗ Em) ∗ (Ex ∗ Po) ∗ Wk ∗ emp) := fun A Sp Tr Bp Em Ex Po Wk => by
        calc iprop(A ∗ Sp ∗ Tr ∗ Bp ∗ (Em ∗ Ex) ∗ Po ∗ Wk)
            ⊢ iprop(A ∗ Sp ∗ Tr ∗ Bp ∗ Em ∗ (Ex ∗ Po) ∗ Wk) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                  (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)))))
          _ ⊢ iprop((A ∗ Sp ∗ Tr ∗ Bp ∗ Em) ∗ (Ex ∗ Po) ∗ Wk) := by
                refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))).trans ?_
                refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)).trans ?_
                refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((A ∗ Sp ∗ Tr ∗ Bp ∗ Em) ∗ (Ex ∗ Po) ∗ Wk ∗ emp) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)
      exact hre _ _ _ _ _ _ _ _
    refine Iris.BI.exists_intro_trans ms' (mt_sep_pure_intro_l ⟨hms'_eq, hrel_g⟩ ?_)
    refine hpack_out.trans (Iris.BI.sep_mono (mtStateInterpStop_intro hwfU' (by simpa [hms'_eq] using hterm')) (Iris.BI.sep_mono ?_ ?_))
    · cases threadNextU ms' tid with
      | done => exact Iris.BI.sep_elim_right
      | runnable _ => exact .rfl
      | blocked _ _ => exact .rfl
    · simp only [hnt, Nat.lt_irrefl, ↓reduceIte]; exact .rfl
  · simp only [hnt, ↓reduceIte, threadCont]
    have hbot :
        iprop((MtStateInterp onExit ms' ∗ Post (threadNext ms' tid) ∗
               wokenRegsPool ms ms' tid ms.nextTid ∗ ⌜False⌝) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
               (ownExclMonAuth ms ∗ exclMonAt tid r))) ⊢ (⌜False⌝ : MtIProp) :=
      Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right))
    exact hbot.trans (Iris.BI.pure_elim' False.elim)


/-- `MtStateInterp` without `blockedRegsPool`, used by non-futex rules whose steps preserve
    `blockedRegsPool` automatically. -/
private def MtStateInterpNoPool (onExit : ProcessOutcome → Prop) (ms : GhostMtState) : MtIProp :=
  iprop(ownMtStateAuth ms ∗
    ⌜MtStateWf ms⌝ ∗
    ⌜match ms.shared.groupExit with
     | none => ∃ t ts, ms.threads t = some ts ∧ ts.status = .Running
     | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms.ms out ∧ onExit out⌝)

private theorem mtStateInterpNoPool_intro {onExit : ProcessOutcome → Prop} {ms : GhostMtState}
    (hwf : MtStateWf ms)
    (hlive : match ms.shared.groupExit with
      | none => ∃ t ts, ms.threads t = some ts ∧ ts.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms.ms out ∧ onExit out) :
    ownMtStateAuth ms ⊢ MtStateInterpNoPool onExit ms := by
  unfold MtStateInterpNoPool
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (mt_sep_pure_intro_l hwf (Iris.BI.pure_intro hlive)))

/-- Pure side-condition certifying that a transition `ms → ms'` by thread `tid` neither blocks
    `tid` nor wakes any other thread and preserves `blockedRegsPool`. -/
private def NoFutexChange (ms ms' : GhostMtState) (tid : Tid) : Prop :=
  (ms'.shared.groupExit = none → blockedRegsPool ms ms.nextTid ⊢ blockedRegsPool ms' ms'.nextTid) ∧
  (∀ t, 1 ≤ t → t < ms.nextTid → t ≠ tid → wokenRegOfThread ms ms' tid t = iprop(emp)) ∧
  (∀ ts', ms'.threads tid = some ts' → ts'.status = .Running → ts'.futexWait = none)

private theorem noFutexChange_setThread_awake {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none) (hawake' : ts'.futexWait = none) :
    NoFutexChange ms (ms.setThread tid ts') tid := by
  refine ⟨fun _ => by rw [blockedRegsPool_setThread_awake hts hawake hawake'], fun t _ _ hne => ?_, ?_⟩
  · rw [wokenRegOfThread_eq]
    simp only [hne, ↓reduceIte, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true]
    cases ms.threads t with
    | none => rfl
    | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
  · intro ts0 h0 _
    simp only [GhostMtState.threads_setThread, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h0
    subst h0; exact hawake'

private theorem noFutexChange_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none) :
    NoFutexChange ms (ms.applyThreadSingle tid ts s' newMon invOthers) tid := by
  refine ⟨fun _ => by rw [blockedRegsPool_applyThreadSingle hts hawake], fun t _ _ hne => ?_, ?_⟩
  · rw [wokenRegOfThread_eq]
    simp only [hne, ↓reduceIte, GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne]
    cases invOthers with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ms.threads t with
      | none => rfl
      | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
    | true =>
      simp only [↓reduceIte]
      cases ms.threads t with
      | none => rfl
      | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw, ThreadState.invalidateExclMonIfChanged]
  · intro ts0 h0 _
    rw [GhostMtState.threads_applyThreadSingle_self] at h0
    cases h0; rfl

private theorem noFutexChange_exitThread_awake {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    {groupExit' : Option ExecStatus}
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none) (hawake' : ts'.futexWait = none) :
    NoFutexChange ms (ms.exitThread tid ts' ms.shared.mem false groupExit') tid := by
  refine ⟨fun _ => ?_, fun t _ _ hne => ?_, ?_⟩
  · have hcongr : blockedRegsPool ms ms.nextTid =
        blockedRegsPool (ms.exitThread tid ts' ms.shared.mem false groupExit')
          (ms.exitThread tid ts' ms.shared.mem false groupExit').nextTid :=
      blockedRegsPool_congr fun t _ _ => by
        rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
        by_cases h : t = tid
        · subst h; rw [hts]
          have h1 : (ms.exitThread t ts' ms.shared.mem false groupExit').threads t = some ts' := by
            unfold GhostMtState.threads GhostMtState.exitThread; simp
          rw [h1]; simp [hawake, hawake']
        · have h1 : (ms.exitThread tid ts' ms.shared.mem false groupExit').threads t = ms.threads t := by
            unfold GhostMtState.threads GhostMtState.exitThread; simp [h]
          rw [h1]
    rw [hcongr]
  · rw [wokenRegOfThread_eq]
    have h1 : (ms.exitThread tid ts' ms.shared.mem false groupExit').threads t = ms.threads t := by
      unfold GhostMtState.threads GhostMtState.exitThread; simp [hne]
    simp only [hne, ↓reduceIte, h1]
    cases ms.threads t with
    | none => rfl
    | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
  · intro ts0 h0 _
    unfold GhostMtState.threads GhostMtState.exitThread at h0
    simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h0
    subst h0; exact hawake'

private theorem wpOneStep_eq_mt {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} :
    wpOneStep onExit tid E pc Post =
      wpOneStepMt onExit tid E pc (fun tn =>
        match tn with
        | .done => Post none
        | .runnable pc' => Post (some pc')
        | .blocked _ _ => iprop(⌜False⌝)) := by
  rw [wpOneStep_eq]; rfl

/-- Shared skeleton for proving non-futex `Pre ⊢ wpOneStep onExit tid E pc Post`: automatically
    frames `blockedRegsPool ms ms.nextTid` and discharges `wokenRegsPool` via `NoFutexChange`. -/
private theorem wpOneStep_intro_running {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Pre : MtIProp} {Post : Option (BitVec 64) → MtIProp}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      MtStateWf ms →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms) ⊢
        iprop(⌜∃ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw⌝ ∗
              ∀ ms'_raw : MtState, ⌜MtStep Program.pureMem ms.ms os ms'_raw⌝ -∗
                ▷ |==> (∃ ms' : GhostMtState,
                        ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid ∧
                         NoFutexChange ms ms' tid⌝ ∗
                        MtStateInterpNoPool onExit ms' ∗
                        Post (threadNextPc ms' tid) ∗
                        (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                         else threadCont (mtWp onExit) ms' ms.nextTid ⊤)))) :
    Pre ⊢ wpOneStep onExit tid E pc Post := by
  rw [wpOneStep_eq_mt]
  refine wpOneStepMt_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine (Iris.BI.sep_mono (hstep ms os ts hwf hge hl hrun hpc hawake) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim (Iris.BI.forall_elim (PROP := MtIProp) ms'_raw)) .rfl).trans ?_
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
  refine (Iris.BI.sep_exists_right (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun ms' => ?_)
  refine Iris.BI.sep_assoc.mp.trans (mt_sep_pure_elim_l fun ⟨hms'_eq, hrel_g, hexcl_ok, hbpool, hwoken, hawake'⟩ => ?_)
  have hpost_eq :
      (match threadNext ms' tid with
       | .done => Post none
       | .runnable pc' => Post (some pc')
       | .blocked _ _ => iprop(⌜False⌝)) = Post (threadNextPc ms' tid) := by
    rw [threadNext_eq, threadNextPc_eq]
    cases hge' : ms'.shared.groupExit with
    | some _ => rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases hts' : ms'.threads tid with
      | none => rfl
      | some ts' =>
        cases hrun' : ts'.status with
        | Running =>
          have hfw' := hawake' ts' hts' hrun'
          simp only [hrun', hfw']
          rfl
        | _ =>
          simp only [hrun']
          rfl
  refine Iris.BI.exists_intro_trans ms' (mt_sep_pure_intro_l ⟨hms'_eq, hrel_g, hexcl_ok⟩ ?_)
  rw [hpost_eq]
  have hcomb :
      iprop(MtStateInterpNoPool onExit ms' ∗
            (Post (threadNextPc ms' tid) ∗
             (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
              else threadCont (mtWp onExit) ms' ms.nextTid ⊤)) ∗
            blockedRegsPool ms ms.nextTid) ⊢
        iprop((MtStateInterpNoPool onExit ms' ∗ blockedRegsPool ms ms.nextTid) ∗
              Post (threadNextPc ms' tid) ∗
              (if ms'.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
               else threadCont (mtWp onExit) ms' ms.nextTid ⊤)) := by
    calc iprop(_ ∗ (_ ∗ _))
        ⊢ iprop(_ ∗ (_ ∗ _)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
      _ ⊢ iprop((_ ∗ _) ∗ _) := Iris.BI.sep_assoc.mpr
  refine (Iris.BI.sep_assoc.mp.trans hcomb).trans (Iris.BI.sep_mono ?_ ?_)
  · unfold MtStateInterpNoPool
    rw [mtStateInterp_eq]
    cases hge' : ms'.shared.groupExit with
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine Iris.BI.sep_elim_left.trans ?_
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
      exact Iris.BI.sep_emp.mpr
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      refine (Iris.BI.sep_mono .rfl (hbpool hge')).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
  · refine Iris.BI.sep_mono .rfl ?_
    exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_trivial hwoken) .rfl)

private theorem threadNextPc_eq_some {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {pc' : BitVec 64}
    (hge : ms.shared.groupExit = none) (hts : ms.threads tid = some ts)
    (hrun : ts.status = .Running) (hpc : ts.pc = pc') :
    threadNextPc ms tid = some pc' := by
  rw [threadNextPc_eq, hge, hts]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hrun, hpc]
  rfl

private theorem assert_pure_mt {φ : Prop} {P : MtIProp} (h : P ⊢ (⌜φ⌝ : MtIProp)) :
    P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.and_intro h .rfl).trans (Iris.BI.pure_elim_left fun hp => mt_sep_pure_intro_l hp .rfl)

private theorem fetchMem_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {rest : MtMachineFrag}
    (hts : ms.threads tid = some ts)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • rest)) :
    Program.pureMem.fetchMem ms.shared.mem pc = some inst := by
  have h1 := mtMachineRelProp_mono_left hrel
  have h2 := ((mtMachineRelProp_threadSingle_iff hts _).mp h1).2.1
  have h3 : MachineRelProp (ms.toThreadSingle ts) (fragCodeAt pc (leBytes32 word) • {}) := by
    have hunit : ({} : MachineFrag) = UORA.unit := rfl
    rw [hunit, ORA.comm.trans UORA.unit_left_id]
    simpa [projectTid_atTid] using h2
  exact fetchMem_of_fragCodeAt_word halign hdec h3

private theorem fetchState_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {rest : MtMachineFrag}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • rest)) :
    Program.pureMem.fetchState (ms.toThreadSingle ts) = some inst := by
  have hfmem := fetchMem_of_mtRel hts halign hdec hrel
  have hic := (mtIcacheRel_mono_left hrel.2.2.2.1).1
  have hsync_byte : ∀ i : Nat, i < 4 → ms.shared.icache (pc + BitVec.ofNat 64 i) = .synced := by
    intro i hi
    have hlen4 : (leBytes32 word).length = 4 := rfl
    have hle64 : (leBytes32 word).length ≤ 2 ^ 64 := by rw [hlen4]; decide
    have hdiff : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
    have hidx : ((pc + BitVec.ofNat 64 i) - pc).toNat < (leBytes32 word).length := by omega
    have hc : (atTid tid (fragCodeAt pc (leBytes32 word))).linux.codeMem (pc + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨(leBytes32 word)[((pc + BitVec.ofNat 64 i) - pc).toNat]'hidx⟩) := by
      simp only [atTid, toLinuxShared, toLinux, toLinuxCore, fragCodeAt, hle64, hidx, ↓reduceIte, ↓reduceDIte]
    have hrk := hic _ _ hc
    cases hst : ms.shared.icache (pc + BitVec.ofNat 64 i) <;> simp [hst, ICacheState.rank] at hrk ⊢
  have hall : (ms.toThreadSingle ts).allIcacheSynced pc 4 = true := by
    have h0 : (ms.toThreadSingle ts).icache pc = .synced := by
      simpa [GhostMtState.toThreadSingle, MtState.toThreadSingle] using hsync_byte 0 (by omega)
    have h1 : (ms.toThreadSingle ts).icache (pc + 1#64) = .synced := by
      simpa [GhostMtState.toThreadSingle, MtState.toThreadSingle] using hsync_byte 1 (by omega)
    have h2 : (ms.toThreadSingle ts).icache (pc + 1#64 + 1#64) = .synced := by
      have : pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 := by bv_omega
      rw [this]; exact hsync_byte 2 (by omega)
    have h3 : (ms.toThreadSingle ts).icache (pc + 1#64 + 1#64 + 1#64) = .synced := by
      have : pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 := by bv_omega
      rw [this]; exact hsync_byte 3 (by omega)
    simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl
  have hall' : (ms.toThreadSingle ts).allIcacheSynced (ms.toThreadSingle ts).pc 4 = true := by
    change (ms.toThreadSingle ts).allIcacheSynced ts.pc 4 = true
    rw [hpc]; exact hall
  simp only [CpuProgram.fetchState, hall', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst
  rw [hpc]; exact hfmem

private theorem mtStateWf_setThread {ms : GhostMtState} {tid os : Tid} {ts ts' : ThreadState}
    (hwf : MtStateWf ms) (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hfw : ts'.futexWait = none)
    (hcct : tid ≠ mainTid → ts'.clearChildTid = none)
    (hmain_run : tid = mainTid → ts.status = .Running → ts'.status = .Running)
    (hdep : ts'.sigTrampolineDepth = 0 := by exact mtStateWf_sigTrampolineDepth hwf tid ts (by simp [GhostMtState.threads, hl])) :
    MtStateWf (ms.setThread tid ts') := by
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hne0 : tid ≠ 0 := by
    intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
  have hlt : tid < ms.nextTid := by
    by_cases h : tid < ms.nextTid
    · exact h
    · exfalso
      have hnone := hwf.2.2.1 tid (Nat.le_of_not_lt h)
      rw [hnone] at hts; cases hts
  refine ⟨hwf.1, ?_, fun t ht => ?_, fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_,
    fun hge => ?_, GhostMtState.coupled_setThread (mtStateWf_coupled hwf) hl hrun,
    fun t ts0 ht0 => ?_,
    (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
    (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
  · simp [GhostMtState.threads_setThread, hne0.symm, hwf.2.1]
  · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    simp [GhostMtState.threads_setThread, hne, hwf.2.2.1 t ht]
  · simp only [GhostMtState.threads_setThread] at ht0
    by_cases ht : (t == tid) = true
    · simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hfw
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hwf.2.2.2.1 t ts0 ht0 hne_r
  · simp only [GhostMtState.threads_setThread] at ht0
    by_cases ht : (t == tid) = true
    · simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
      have hteq : t = tid := beq_iff_eq.mp ht
      subst ht0; subst hteq; exact hcct hnem
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hwf.2.2.2.2.1 t ts0 hnem ht0
  · obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.1 hge
    by_cases hm : mainTid = tid
    · subst hm
      rw [hts] at hmts; cases hmts
      exact ⟨ts', by simp [GhostMtState.threads_setThread], hmain_run rfl hmrun⟩
    · exact ⟨mts, by simp [GhostMtState.threads_setThread, hm, hmts], hmrun⟩
  · simp only [GhostMtState.threads_setThread] at ht0
    by_cases ht : (t == tid) = true
    · simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hdep
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
      exact mtStateWf_sigTrampolineDepth hwf t ts0 ht0

private theorem mtSigStateInv_setThread {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    (hsig : MtSigStateInv ms) (hts : ms.threads tid = some ts)
    (hsp : ts'.sigPending = ts.sigPending) (hsm : ts'.sigMask = ts.sigMask) :
    MtSigStateInv (ms.setThread tid ts') := by
  refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
  simp only [GhostMtState.threads_setThread] at ht0
  by_cases h : (t == tid) = true
  · simp only [h, ↓reduceIte, Option.some.injEq] at ht0
    subst ht0
    rw [hsp, hsm]
    exact hsig.2 tid ts hts
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0
    exact hsig.2 t ts0 ht0

private theorem machineRegsOfThread_write_x0 (ts : ThreadState) (v : BitVec 64)
    (pc' : BitVec 64) (mon' : Option ExclMonitor) (cct' : Option (BitVec 64))
    (st' : ExecStatus) (fw' : Option (BitVec 64)) (sve' : SveState) :
    machineRegsOfThread { ts with
      regs := ts.regs.write 0#5 v, pc := pc', exclMon := mon',
      clearChildTid := cct', status := st', futexWait := fw', sve := sve' } =
      { machineRegsOfThread ts with x0 := v } := by
  have h1 := MachineRegs.ofState_writeReg64 ((default : MtState).toThreadSingle ts) Reg.x0 v
  exact h1

private theorem machineRegsOfThread_write_x0_sp (ts : ThreadState) (v sp' : BitVec 64)
    (pc' tp' : BitVec 64) (ef' : List Bool) (sve' : SveState) (mon' : Option ExclMonitor)
    (st' : ExecStatus) (sas' : SigAltStack) (spnd' : BitVec 64) (cct' fw' : Option (BitVec 64)) :
    machineRegsOfThread { ts with
      regs := ts.regs.write 0#5 v, sp := sp', pc := pc', tpidrEl0 := tp',
      exclFails := ef', sve := sve', exclMon := mon', status := st', sigAltStack := sas',
      sigPending := spnd', clearChildTid := cct', futexWait := fw' } =
      { machineRegsOfThread ts with x0 := v, sp := sp' } := by
  have h1 := MachineRegs.ofState_writeReg64
    (((default : MtState).toThreadSingle ts).writeReg64 Reg.x0 v) Reg.sp sp'
  rw [MachineRegs.ofState_writeReg64] at h1
  exact h1

private theorem mtMachineRelProp_setThread_regs {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    {rb rb' : MachineRegs}
    (hts : ms.threads tid = some ts)
    (hrb' : machineRegsOfThread ts' = rb')
    (htp : ts'.tpidrEl0 = ts.tpidrEl0)
    (hef : ts'.exclFails = ts.exclFails)
    (hsas : ts'.sigAltStack = ts.sigAltStack)
    (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending) :
    ∀ f_frame : MtMachineFrag,
      MtMachineRelProp ms (atTid tid (fragRegs rb) • f_frame) →
      MtMachineRelProp (ms.setThread tid ts') (atTid tid (fragRegs rb') • f_frame) := by
  intro f_frame ⟨hT, hSh, hL, hIc, hZva, hCl⟩
  have htid_regs_eq : ((atTid tid (fragRegs rb) • f_frame).threads tid).regs =
      some (Iris.Excl.excl (DiscreteVal.mk rb)) • (f_frame.threads tid).regs := by
    simp [atTid, toThreadCpu, fragRegs, fragRegsCore]
  have htid_ne : (atTid tid (fragRegs rb) • f_frame).threads tid ≠ {} := by
    intro h0
    have hr := congrArg ThreadCpuFrag.regs h0
    rw [htid_regs_eq] at hr
    cases hfr : (f_frame.threads tid).regs with
    | none => rw [hfr] at hr; cases hr
    | some _ => rw [hfr] at hr; cases hr
  obtain ⟨ts0, hts0, htr0⟩ := hT tid htid_ne
  rw [hts] at hts0; cases hts0
  have htr0_r : ExclOptRel (fun r => machineRegsOfThread ts = r)
      (some (Iris.Excl.excl (DiscreteVal.mk rb)) • (f_frame.threads tid).regs) := by
    rw [← htid_regs_eq]; exact htr0.1
  have hfr_none : (f_frame.threads tid).regs = none :=
    (exclOptRel_op_some_frame_none htr0_r).1
  have hSh' : SharedLinuxOnly (atTid tid (fragRegs rb') • f_frame).linux := hSh
  have hL' : LinuxMemRel arm64VaSlotConfig (ms.setThread tid ts').shared.mem
      (ms.setThread tid ts').toLinuxOsState (atTid tid (fragRegs rb') • f_frame).linux :=
    (linuxMemRel_eq_of_sharedOnly
      (os1 := ms.toLinuxOsState) (os2 := (ms.setThread tid ts').toLinuxOsState)
      rfl rfl rfl rfl rfl rfl hSh).mp hL
  refine ⟨fun t hne => ?_, hSh', hL', hIc, hZva, hCl⟩
  by_cases ht : t = tid
  · subst ht
    refine ⟨ts', by simp [GhostMtState.threads_setThread], ?_⟩
    have hregs' : ExclOptRel (fun r => machineRegsOfThread ts' = r)
        ((atTid t (fragRegs rb') • f_frame).threads t).regs := by
      have heq' : ((atTid t (fragRegs rb') • f_frame).threads t).regs =
          some (Iris.Excl.excl (DiscreteVal.mk rb')) • (f_frame.threads t).regs := by
        simp [atTid, toThreadCpu, fragRegs, fragRegsCore]
      rw [heq', hfr_none]
      exact hrb'
    have htp' : DfracAgreeOptRel ts'.tpidrEl0 ((atTid t (fragRegs rb') • f_frame).threads t).tpidr := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore, htp] using htr0.2.1
    have hef' : ∀ k, ((atTid t (fragRegs rb') • f_frame).threads t).exclBound.bound = some k →
        ts'.exclFails.length ≤ k := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore, hef] using htr0.2.2.1
    have hsas' : ExclOptRel (fun x => ts'.sigAltStack = x)
        ((atTid t (fragRegs rb') • f_frame).threads t).sigAltStack := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore, hsas] using htr0.2.2.2.1
    have hsm' : ExclOptRel (fun x => ts'.sigMask = x)
        ((atTid t (fragRegs rb') • f_frame).threads t).sigMask := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore, hsm] using htr0.2.2.2.2.1
    have hsp' : ExclOptRel (fun x => ts'.sigPending = x)
        ((atTid t (fragRegs rb') • f_frame).threads t).sigPending := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore, hsp] using htr0.2.2.2.2.2.1
    have hdit' : ✓ ((atTid t (fragRegs rb') • f_frame).threads t).dit := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.1
    have hmon' : ✓ ((atTid t (fragRegs rb') • f_frame).threads t).exclMon := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.1
    have haddr' : ✓ ((atTid t (fragRegs rb') • f_frame).threads t).exclMonAddr := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2.1
    have hconc' : ✓ ((atTid t (fragRegs rb') • f_frame).threads t).concExclMonAddr := by
      simpa [atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2.2
    exact ⟨hregs', htp', hef', hsas', hsm', hsp', hdit', hmon', haddr', hconc'⟩
  · have hth_eq : (atTid tid (fragRegs rb') • f_frame).threads t =
        (atTid tid (fragRegs rb) • f_frame).threads t := by
      simp [atTid, ht]
    rw [hth_eq] at hne ⊢
    obtain ⟨ts1, hts1, htr1⟩ := hT t hne
    exact ⟨ts1, by simp [GhostMtState.threads_setThread, ht, hts1], htr1⟩

private theorem mtMachineRelProp_setThread_groupExit {ms ms' : GhostMtState} {tid : Tid}
    {ts ts' : ThreadState}
    (hts : ms.threads tid = some ts)
    (hmem : ms'.shared.mem = ms.shared.mem)
    (hbrkS : ms'.shared.brkStart = ms.shared.brkStart)
    (hbrk : ms'.shared.brk = ms.shared.brk)
    (hfs : ms'.shared.fs = ms.shared.fs)
    (htr : ms'.shared.trace = ms.shared.trace)
    (hsa : ms'.shared.sigActions = ms.shared.sigActions)
    (hpm : ms'.shared.physMemAvail = ms.shared.physMemAvail)
    (hic : ms'.shared.icache = ms.shared.icache)
    (hth : ∀ t, ms'.threads t = if t == tid then some ts' else ms.threads t)
    (hregs : machineRegsOfThread ts' = machineRegsOfThread ts)
    (htp : ts'.tpidrEl0 = ts.tpidrEl0)
    (hef : ts'.exclFails = ts.exclFails)
    (hsas : ts'.sigAltStack = ts.sigAltStack)
    (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending)
    (f_frame : MtMachineFrag)
    (hrel : MtMachineRelProp ms f_frame)
    (hstk : ms'.shared.isStackByte = ms.shared.isStackByte := by rfl) :
    MtMachineRelProp ms' f_frame := by
  rcases hrel with ⟨hT, hSh, hL, hIc, hZva, hCl, hCpu⟩
  refine ⟨fun t hne => ?_, hSh, ?_, ?_, hZva, hCl, hCpu⟩
  · obtain ⟨ts1, hts1, htr1⟩ := hT t hne
    rw [hth]
    by_cases ht : t = tid
    · subst ht
      rw [hts] at hts1; cases hts1
      refine ⟨ts', by simp, ?_⟩
      exact ⟨by simpa [hregs] using htr1.1, by simpa [htp] using htr1.2.1,
        by simpa [hef] using htr1.2.2.1, by simpa [hsas] using htr1.2.2.2.1,
        by simpa [hsm] using htr1.2.2.2.2.1, by simpa [hsp] using htr1.2.2.2.2.2.1,
        htr1.2.2.2.2.2.2⟩
    · exact ⟨ts1, by simp [ht, hts1], htr1⟩
  · rw [hmem]
    exact (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms'.toLinuxOsState)
      hbrkS.symm hbrk.symm hfs.symm htr.symm hsa.symm hpm.symm hSh (hstk := hstk.symm)).mp hL
  · rcases hIc with ⟨hc, hrx⟩
    exact ⟨fun a ag ha => by rw [hic]; exact hc a ag ha,
      fun a r hr => by rw [hmem, hic]; exact hrx a r hr⟩

private theorem mtDitRel_of_noDit_swap {ms ms' : GhostMtState} {f f' f_frame : MtMachineFrag}
    (hf : ∀ t, (f.threads t).dit = none)
    (hf' : ∀ t, (f'.threads t).dit = none)
    (hth : ∀ t ts, ms.threads t = some ts → ∃ ts', ms'.threads t = some ts' ∧ ts'.dit = ts.dit)
    (hdit : MtDitRel ms (f • f_frame)) :
    MtDitRel ms' (f' • f_frame) := by
  intro t hne
  have heq : ((f' • f_frame).threads t).dit = (f_frame.threads t).dit := by
    change (f'.threads t).dit • (f_frame.threads t).dit = (f_frame.threads t).dit
    rw [hf' t]; rfl
  have heq0 : ((f • f_frame).threads t).dit = (f_frame.threads t).dit := by
    change (f.threads t).dit • (f_frame.threads t).dit = (f_frame.threads t).dit
    rw [hf t]; rfl
  rw [heq] at hne ⊢
  obtain ⟨ts, hts, hd⟩ := hdit t (by rw [heq0]; exact hne)
  obtain ⟨ts', hts', hdeq⟩ := hth t ts hts
  exact ⟨ts', hts', hdeq.symm ▸ (by rwa [heq0] at hd)⟩

private theorem atTid_dit_none (tid : Tid) (f : MachineFrag) (t : Tid) :
    ((atTid tid f).threads t).dit = none := by
  dsimp only [atTid]; split <;> rfl

private theorem exclMonPreserved_setThread_none {ms : GhostMtState} {tid : Tid} {ts' : ThreadState}
    (hnone : ts'.exclMon = none) :
    ExclMonPreservedOrCleared ms (ms.setThread tid ts') :=
  exclMonPreservedOrCleared_setThread hnone

private theorem mtHwMonRel_conc_regs_swap {ms ms' : GhostMtState} {tid : Tid} {rb rb' : MachineRegs}
    (hzva : ms'.shared.zvaGranule = ms.shared.zvaGranule)
    (hcl : ms'.shared.cacheLine = ms.shared.cacheLine)
    (hmon : ExclMonPreservedOrCleared ms ms')
    (ff : MtMachineFrag) (hhw : MtHwMonRel .conc ms (atTid tid (fragRegs rb) • ff))
    (hcpu : ms'.shared.cpu = ms.shared.cpu := by rfl) :
    MtHwMonRel .conc ms' (atTid tid (fragRegs rb') • ff) :=
  mtHwMonRel_conc_preserved_swap (f := atTid tid (fragRegs rb)) (f' := atTid tid (fragRegs rb'))
    (fun t => by dsimp only [atTid, toThreadCpu, fragRegs, fragRegsCore]; split <;> rfl)
    (fun t => by dsimp only [atTid, toThreadCpu, fragRegs, fragRegsCore]; split <;> rfl)
    rfl rfl hzva hcl hmon hhw (hcpu := hcpu)

/-! ## 1. Lifting Single-Threaded `RawStepAt4` Contracts into `wpOneStep` -/

private theorem exclMonOptRel_false_of_unknownOnly_op
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (ha : ExclMonUnknownOnly a) (hb : ExclMonOptRel false b) (hv : ✓ (a • b)) :
    ExclMonOptRel false (a • b) := by
  cases a with
  | none => exact hb
  | some ea =>
    cases ea with
    | invalid => exact False.elim ha
    | excl va =>
      rcases va with ⟨va⟩
      cases va with
      | some _ => exact False.elim ha
      | none =>
        cases b with
        | none => trivial
        | some eb => exact False.elim hv

private theorem exclMonOptRel_valid_local {mon : Bool}
    {x : Option (Iris.Excl (DiscreteVal (Option Bool)))} (h : ExclMonOptRel mon x) : ✓ x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

private theorem exclMonOptRel_mono_right_local {mon : Bool}
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonOptRel mon (a • b)) : ExclMonOptRel mon b := by
  cases a with
  | none => exact h
  | some ea =>
    cases b with
    | none => trivial
    | some eb => exact False.elim h

private theorem stateInterp_bupd_of_mon {s s' : State} {mon' : Bool}
    {P Q : Iris.UPred WorldUR}
    (hQ_tp : WorldNoTpidrOwn Q)
    (hupd : iprop(StateInterp s ∗ P) ⊢ |==> iprop(StateInterpMon mon' s' ∗ Q)) :
    iprop(StateInterp s ∗ P) ⊢ |==> iprop(StateInterp s' ∗ Q) := by
  intro n r hr k rf hkn hvr
  have hrf_auth_mon : rf.1.auth = none ∧ ExclMonOptRel false rf.1.frag.exclMon := by
    obtain ⟨ra, rp, hord_rp, hauth_ra, _⟩ := hr
    have hauth_r : (●V (DiscreteVal.mk (s, false, false)) : MachineUR) ≼ₒ{n} r.val.1 :=
      (ORA.ordN_trans hauth_ra
        (ORA.ordN_trans (Iris.Ordered.ordN_of_ord _ (Iris.IncOrd.inc_ord ⟨rp, rfl⟩)) hord_rp)).1
    obtain ⟨ca, hca⟩ := OrdIncN.ordN_incN hauth_r
    have hca_eq : r.val.1 = (●V (DiscreteVal.mk (s, false, false)) : MachineUR) • ca :=
      Iris.OFE.Discrete.discrete_0 (hca.le (Nat.zero_le _))
    have hv1 : ✓{k} ((●V (DiscreteVal.mk (s, false, false)) : MachineUR) • (ca • rf.1)) := by
      have h0 : ✓{k} (r.val.1 • rf.1) := hvr.1
      rwa [hca_eq, ← ORA.assoc] at h0
    have hrest_none : (ca • rf.1).auth = none := view_auth_one_op_auth_none hv1
    have hrf_none : rf.1.auth = none := by
      have hcomm : (rf.1 • ca).auth = none := by rw [ORA.comm]; exact hrest_none
      cases hrf : rf.1.auth with
      | none => rfl
      | some p =>
        cases hca_a : ca.auth with
        | none =>
          change rf.1.auth • ca.auth = none at hcomm
          rw [hrf, hca_a] at hcomm; cases hcomm
        | some q =>
          change rf.1.auth • ca.auth = none at hcomm
          rw [hrf, hca_a] at hcomm; cases hcomm
    have hca_none : ca.auth = none := by
      cases hca_a : ca.auth with
      | none => rfl
      | some p =>
        change ca.auth • rf.1.auth = none at hrest_none
        rw [hca_a, hrf_none] at hrest_none; cases hrest_none
    have hcomb : ca • rf.1 = (◯V (ca.frag • rf.1.frag) : MachineUR) := by
      cases ca with
      | mk ca_a ca_f =>
        cases hrf1 : rf.1 with
        | mk rf_a rf_f =>
          rw [hrf1] at hrf_none
          simp only at hca_none hrf_none
          subst hca_none; subst hrf_none; rfl
    rw [hcomb] at hv1
    have hrel := (Iris.View.auth_one_op_frag_validN_iff (n := k)).mp hv1
    exact ⟨hrf_none, exclMonOptRel_mono_right_local hrel.2.2.2.2.1⟩
  obtain ⟨w', hvw', hpost_w'⟩ := hupd n r hr k rf hkn hvr
  obtain ⟨wa, wq, hord_wq, hwa_auth, hq_holds⟩ := hpost_w'
  obtain ⟨cw_auth, hcw_auth_dist⟩ := OrdIncN.ordN_incN hwa_auth
  have hcw_auth : wa = ((●V (DiscreteVal.mk (s', false, mon')), UORA.unit, UORA.unit) : WorldUR) • cw_auth :=
    Iris.OFE.Discrete.discrete_0 (hcw_auth_dist.le (Nat.zero_le _))
  obtain ⟨c_wq, hc_wq⟩ := OrdIncN.ordN_incN hord_wq
  have hw'_eq : w' = (wa • wq) • c_wq := Iris.OFE.Discrete.discrete_0 (hc_wq.le (Nat.zero_le _))
  have hvw1 : ✓{k} (w'.1 • rf.1) := hvw'.1
  have hw'_1 : w'.1 = (●V (DiscreteVal.mk (s', false, mon')) : MachineUR) • (cw_auth.1 • (wq.1 • c_wq.1)) := by
    rw [hw'_eq, hcw_auth]
    change (((●V (DiscreteVal.mk (s', false, mon')) : MachineUR) • cw_auth.1) • wq.1) • c_wq.1 = _
    rw [← ORA.assoc, ← ORA.assoc]
  have hrest_none : ((cw_auth.1 • (wq.1 • c_wq.1)) • rf.1).auth = none := by
    rw [hw'_1, ← ORA.assoc] at hvw1
    exact view_auth_one_op_auth_none hvw1
  have hrest_w'_none : (cw_auth.1 • (wq.1 • c_wq.1)).auth = none := by
    cases hx : (cw_auth.1 • (wq.1 • c_wq.1)).auth with
    | none => rfl
    | some p =>
      change (cw_auth.1 • (wq.1 • c_wq.1)).auth • rf.1.auth = none at hrest_none
      rw [hx, hrf_auth_mon.1] at hrest_none; cases hrest_none
  have hw'_auth : w'.1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, mon'))) := by
    rw [hw'_1]
    change some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, mon'))) • (cw_auth.1 • (wq.1 • c_wq.1)).auth = _
    rw [hrest_w'_none]; rfl
  have hs'_rel : UserVaMapped s'.mem ∧ SigStateInvCore s'.os ∧
      arm64LinuxCpuView.stateInv s' ∧
      MachineRelProp s' (w'.1.frag • rf.1.frag) ∧
      ExclMonOptRel mon' (w'.1.frag • rf.1.frag).exclMon ∧
      HwMonRel arm64LinuxCpuView s' (w'.1.frag • rf.1.frag).hwMon := by
    have hcomb : w'.1 • rf.1 =
        (●V (DiscreteVal.mk (s', false, mon')) : MachineUR) • (◯V (w'.1.frag • rf.1.frag) : MachineUR) := by
      cases hw1 : w'.1 with
      | mk wa1 wf1 =>
        cases hrf1 : rf.1 with
        | mk rfa1 rff1 =>
          rw [hw1] at hw'_auth
          have hrf_a := hrf_auth_mon.1; rw [hrf1] at hrf_a
          simp only at hw'_auth hrf_a
          subst hw'_auth; subst hrf_a
          exact congrArg (Iris.View.mk _) (UORA.unit_left_id (α := MachineFrag)).symm
    rw [hcomb] at hvw1
    exact (Iris.View.auth_one_op_frag_validN_iff (n := k)).mp hvw1
  let w'' : WorldUR :=
    (⟨some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, false))), coreTpidrFrag w'.1.frag⟩,
     w'.2.1, w'.2.2)
  have hvw'' : ✓{k} (w'' • rf) := by
    refine ⟨?_, hvw'.2.1, hvw'.2.2⟩
    have hcomb'' : w''.1 • rf.1 =
        (●V (DiscreteVal.mk (s', false, false)) : MachineUR) •
        (◯V (coreTpidrFrag w'.1.frag • rf.1.frag) : MachineUR) := by
      cases hrf1 : rf.1 with
      | mk rfa1 rff1 =>
        have hrf_a := hrf_auth_mon.1; rw [hrf1] at hrf_a
        simp only at hrf_a; subst hrf_a
        exact congrArg (Iris.View.mk _) (UORA.unit_left_id (α := MachineFrag)).symm
    change ✓{k} (w''.1 • rf.1)
    rw [hcomb'']
    refine (Iris.View.auth_one_op_frag_validN_iff (n := k)).mpr ⟨hs'_rel.1, hs'_rel.2.1,
      hs'_rel.2.2.1,
      machineRelPropOom_coreTpidrFrag hs'_rel.2.2.2.1, ?_, ?_⟩
    · exact exclMonOptRel_false_of_unknownOnly_op
        (coreTpidrFrag_exclMonUnknownOnly (ORA.valid_op_left (exclMonOptRel_valid_local hs'_rel.2.2.2.2.1)))
        hrf_auth_mon.2
        (forgetExclMonVal_op_valid (exclMonOptRel_valid_local hs'_rel.2.2.2.2.1))
    · refine ⟨?_, hs'_rel.2.2.2.2.2.2.1, hs'_rel.2.2.2.2.2.2.2⟩
      have haddr := hs'_rel.2.2.2.2.2.1
      change ExclMonAddrRel (arm64LinuxCpuView.stateExclMon s')
        (w'.1.frag.hwMon.exclMonAddr • rf.1.frag.hwMon.exclMonAddr) at haddr
      change ExclMonAddrRel (arm64LinuxCpuView.stateExclMon s')
        (forgetExclMonAddrVal w'.1.frag.hwMon.exclMonAddr • rf.1.frag.hwMon.exclMonAddr)
      cases ha : w'.1.frag.hwMon.exclMonAddr with
      | none => rw [ha] at haddr; exact haddr
      | some ea =>
        cases ea with
        | invalid => rw [ha] at haddr; cases hb : rf.1.frag.hwMon.exclMonAddr <;> rw [hb] at haddr <;> exact False.elim haddr
        | excl _ =>
          cases hb : rf.1.frag.hwMon.exclMonAddr with
          | none => trivial
          | some _ => rw [ha, hb] at haddr; exact False.elim haddr
  refine ⟨w'', hvw'', ?_⟩
  have hwq_auth_none : wq.1.auth = none := by
    cases hwqa : wq.1.auth with
    | none => rfl
    | some p =>
      have h1 : (wq.1 • c_wq.1).auth = none := by
        cases h2 : (wq.1 • c_wq.1).auth with
        | none => rfl
        | some q =>
          change cw_auth.1.auth • (wq.1 • c_wq.1).auth = none at hrest_w'_none
          cases hcwa : cw_auth.1.auth <;> rw [hcwa, h2] at hrest_w'_none <;> cases hrest_w'_none
      change wq.1.auth • c_wq.1.auth = none at h1
      cases hcqa : c_wq.1.auth <;> rw [hwqa, hcqa] at h1 <;> cases h1
  have hfrag_inc : wq.1.frag ≼ w'.1.frag := by
    refine ⟨wa.1.frag • c_wq.1.frag, ?_⟩
    rw [hw'_eq]
    change (wa.1.frag • wq.1.frag) • c_wq.1.frag = wq.1.frag • (wa.1.frag • c_wq.1.frag)
    rw [ORA.comm (x := wa.1.frag), ← ORA.assoc]
  obtain ⟨cf_core, hcf_core⟩ := coreTpidrFrag_mono hfrag_inc
  have hq_c : Q.holds k ⟨coreTpidrWorld wq, coreTpidrWorld_validN
      (ORA.validN_op_right (ORA.validN_op_left (by rw [← hw'_eq]; exact ORA.validN_op_left hvw')))⟩ :=
    hQ_tp.noTpidrOwn k ⟨wq, ORA.validN_op_right (ORA.validN_op_left (by rw [← hw'_eq]; exact ORA.validN_op_left hvw'))⟩ hq_holds
  refine ⟨((●V (DiscreteVal.mk (s', false, false)) : MachineUR), UORA.unit, UORA.unit),
          coreTpidrWorld wq, ?_, ORA.ordN_refl _, hq_c⟩
  refine Iris.Ordered.ordN_of_ord k (Iris.IncOrd.inc_ord
    ⟨(◯V cf_core, wa.2.1 • c_wq.2.1, wa.2.2 • c_wq.2.2), ?_⟩)
  apply Prod.ext
  · change ({ auth := _, frag := _ } : MachineUR) = ({ auth := _, frag := _ } : MachineUR)
    congr 1
    · change some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, false))) =
        ORA.op (ORA.op (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, false)))) wq.1.auth) none
      rw [hwq_auth_none]; rfl
    · change coreTpidrFrag w'.1.frag = ORA.op (ORA.op (UORA.unit : MachineFrag) (coreTpidrFrag wq.1.frag)) cf_core
      rw [UORA.unit_left_id, hcf_core]
  · apply Prod.ext
    · change w'.2.1 = ORA.op (ORA.op (UORA.unit : StopTraceUR) wq.2.1) (wa.2.1 • c_wq.2.1)
      rw [hw'_eq]
      change ORA.op (ORA.op wa.2.1 wq.2.1) c_wq.2.1 =
        ORA.op (ORA.op (UORA.unit : StopTraceUR) wq.2.1) (ORA.op wa.2.1 c_wq.2.1)
      rw [UORA.unit_left_id, ORA.comm (x := wa.2.1), ← ORA.assoc]
    · change w'.2.2 = ORA.op (ORA.op (UORA.unit : GhostUR) wq.2.2) (wa.2.2 • c_wq.2.2)
      rw [hw'_eq]
      change ORA.op (ORA.op wa.2.2 wq.2.2) c_wq.2.2 =
        ORA.op (ORA.op (UORA.unit : GhostUR) wq.2.2) (ORA.op wa.2.2 c_wq.2.2)
      rw [UORA.unit_left_id, ORA.comm (x := wa.2.2), ← ORA.assoc]

/-- Lift any single-threaded `RawStepAt4` transition contract for a non-threading instruction or
    non-threading syscall into `{Extra}`-polymorphic, `WpMode`-polymorphic
    `MtWpUnified.wpOneStepModeStop` at arbitrary mask `E`, specializing the next PC to
    `.runnable (pc + 4#64)`. -/
theorem wpOneStepModeStop_of_rawStepAt4 {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {word : BitVec 32} {r : ExclRes}
    {P Q : Iris.UPred WorldUR}
    (hraw : RawStepAt4 word pc P Q)
    (hns_of_P : ∀ inst, Arm64.decode word = some inst →
      ∀ ms ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
        (iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPredFor tid P) : MtIPropFor Extra) ⊢
          ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts)⌝)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop(erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
          ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ⊢
      wpOneStepModeStop (Extra := Extra) m Program.pureMem stop childWp tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ exclMonAt tid none ∗ liftTidUPredFor tid Q)) := by
  rcases hraw with ⟨halign, inst, hdec, _hready, hstep⟩
  have hQ_ex_tp : ∀ s' : State, WorldNoTpidrOwn
      iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ (⌜nextPc = pc + 4#64⌝ ∗ Q)) :=
    fun _ => @worldNoTpidrOwn_exists _ _ fun _ =>
      @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
        (@worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _) hQ_tp)
  have hwp := wpOneStepModeStop_of_world_step (Extra := Extra) (m := m) (stop := stop)
    (childWp := childWp) (tid := tid) (E := E) (r := r)
    (Q := fun nextPc => iprop(⌜nextPc = pc + 4#64⌝ ∗ Q)) halign hdec
    (fun ms ts hts hrun hpc =>
      (hns_of_P inst hdec ms ts hts hrun hpc).trans
        (Iris.BI.pure_mono fun hns => ⟨hns, step_pureMem_exists_of_running hrun⟩))
    (fun s hrun hpc hfetch s' hst => by
      have h1 : iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
          |==> iprop(StateInterpMon (arm64ExclMonNext Program.pureMem s s' false) s' ∗
                     (∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ (⌜nextPc = pc + 4#64⌝ ∗ Q))) := by
        refine (hstep false s hrun hpc hfetch s' hst).trans (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_))
        refine Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_))
        exact Iris.BI.sep_mono .rfl (Iris.BI.exists_intro_trans nextPc .rfl)
      have h2 := stateInterp_bupd_of_mon (hQ_ex_tp s') h1
      refine h2.trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.sep_exists_left.mp.trans (Iris.BI.exists_elim fun nextPc => ?_)
      refine Iris.BI.exists_intro_trans nextPc ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
    (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _) hQ_tp)
  refine hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine Iris.BI.exists_elim fun pc' => ?_
  refine mtU_sep_pure_elim_l fun htn => ?_
  refine (Iris.BI.sep_mono .rfl (liftTidUPredFor_pure_sep tid _ _)).trans ?_
  refine (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)).trans ?_
  refine mtU_sep_pure_elim_l fun hpc' => ?_
  subst hpc'
  exact mtU_sep_pure_intro_l htn .rfl

/-- Direct specialization of `wpOneStepModeStop_of_rawStepAt4` for any non-`SVC #0`,
    non-exclusive-store AArch64 instruction across arbitrary `{Extra}` and `WpMode`. -/
theorem wpOneStepModeStop_of_rawStepAt4_nonSvc {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {r : ExclRes}
    {P Q : Iris.UPred WorldUR}
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstr inst = false)
    (hraw : RawStepAt4 word pc P Q)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial))
    (hnot_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl) :
    iprop(erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
          ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ⊢
      wpOneStepModeStop (Extra := Extra) m Program.pureMem stop childWp tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ exclMonAt tid none ∗ liftTidUPredFor tid Q)) :=
  wpOneStepModeStop_of_rawStepAt4 hraw (fun inst' hdec' _ _ _ _ _ => by
    rw [hdec] at hdec'; cases hdec'
    exact Iris.BI.pure_intro (by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨hnot_svc, hnot_stxr, hnot_dit, hnot_ldxr⟩)) hQ_tp

/-- Lift any single-threaded `RawStepAt4` transition into `wpOneStep` while minting one later
    credit `£ 1` directly into the postcondition! -/
theorem wpOneStep_of_rawStepAt4_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {P Q : Iris.UPred WorldUR}
    (hraw : RawStepAt4 word pc P Q)
    (hns_of_P : ∀ inst, Arm64.decode word = some inst →
      ∀ ms ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
        (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPred tid P) : MtIProp) ⊢
          ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts)⌝)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop((£ 1 : MtIProp) ∗ ⌜opc = some (pc + 4#64)⌝ ∗ liftTidUPred tid Q)) := by
  rcases hraw with ⟨halign, inst, hdec, _hready, hstep⟩
  have hQ_ex_tp : ∀ s' : State, WorldNoTpidrOwn
      iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ (⌜nextPc = pc + 4#64⌝ ∗ Q)) :=
    fun _ => @worldNoTpidrOwn_exists _ _ fun _ =>
      @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
        (@worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _) hQ_tp)
  have hwp := wpOneStep_of_world_step_lc (onExit := onExit) (tid := tid) (E := E)
    (Q := fun nextPc => iprop(⌜nextPc = pc + 4#64⌝ ∗ Q)) halign hdec
    (fun ms ts hts hrun hpc =>
      (hns_of_P inst hdec ms ts hts hrun hpc).trans
        (Iris.BI.pure_mono fun hns => ⟨hns, step_pureMem_exists_of_running hrun⟩))
    (fun s hrun hpc hfetch s' hst => by
      have h1 : iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
          |==> iprop(StateInterpMon (arm64ExclMonNext Program.pureMem s s' false) s' ∗
                     (∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ (⌜nextPc = pc + 4#64⌝ ∗ Q))) := by
        refine (hstep false s hrun hpc hfetch s' hst).trans (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_))
        refine Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_))
        exact Iris.BI.sep_mono .rfl (Iris.BI.exists_intro_trans nextPc .rfl)
      have h2 := stateInterp_bupd_of_mon (hQ_ex_tp s') h1
      refine h2.trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.sep_exists_left.mp.trans (Iris.BI.exists_elim fun nextPc => ?_)
      refine Iris.BI.exists_intro_trans nextPc ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
    (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _) hQ_tp)
  refine hwp.trans (wpOneStep_mono fun opc => Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.exists_elim fun pc' => ?_
  refine mt_sep_pure_elim_l fun hopc => ?_
  refine (liftTidUPred_pure_sep tid _ _).trans ?_
  refine mt_sep_pure_elim_l fun hpc' => ?_
  subst hpc'
  exact mt_sep_pure_intro_l hopc .rfl

/-- Lift any single-threaded `RawStepAt4` transition contract for a non-threading instruction or
    non-threading syscall into `wpOneStep` at arbitrary mask `E`, specializing the next PC to
    `some (pc + 4#64)`. -/
theorem wpOneStep_of_rawStepAt4 {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {P Q : Iris.UPred WorldUR}
    (hraw : RawStepAt4 word pc P Q)
    (hns_of_P : ∀ inst, Arm64.decode word = some inst →
      ∀ ms ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
        (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPred tid P) : MtIProp) ⊢
          ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts)⌝)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(⌜opc = some (pc + 4#64)⌝ ∗ liftTidUPred tid Q)) :=
  (wpOneStep_of_rawStepAt4_lc hraw hns_of_P hQ_tp).trans (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Direct specialization of `wpOneStep_of_rawStepAt4_lc` for any non-`SVC #0`, non-exclusive-store
    AArch64 instruction, minting `£ 1`. -/
theorem wpOneStep_of_rawStepAt4_nonSvc_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {P Q : Iris.UPred WorldUR}
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstr inst = false)
    (hraw : RawStepAt4 word pc P Q)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial))
    (hnot_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop((£ 1 : MtIProp) ∗ ⌜opc = some (pc + 4#64)⌝ ∗ liftTidUPred tid Q)) :=
  wpOneStep_of_rawStepAt4_lc hraw (fun inst' hdec' _ _ _ _ _ => by
    rw [hdec] at hdec'; cases hdec'
    exact Iris.BI.pure_intro (by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨hnot_svc, hnot_stxr, hnot_dit, hnot_ldxr⟩)) hQ_tp

/-- Direct specialization of `wpOneStep_of_rawStepAt4` for any non-`SVC #0`, non-exclusive-store
    AArch64 instruction (no `IsNonMtSpecialInst` side-proof needed). -/
theorem wpOneStep_of_rawStepAt4_nonSvc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {P Q : Iris.UPred WorldUR}
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstr inst = false)
    (hraw : RawStepAt4 word pc P Q)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial))
    (hnot_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(⌜opc = some (pc + 4#64)⌝ ∗ liftTidUPred tid Q)) :=
  (wpOneStep_of_rawStepAt4_nonSvc_lc hdec hnot_svc hnot_stxr hraw hQ_tp hnot_dit hnot_ldxr).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-! ## 2. Multi-Threaded Linux AArch64 Syscall Rules -/

/-- `SYS_gettid` (`178`) on thread `tid` at arbitrary mask `E`: returns the thread's OS TID
    `osTid` (`1 ≤ osTid < PID_MAX_LIMIT`, with `tid = mainTid ↔ osTid = mainTid`) in `X0` and
    advances `PC` by 4 without touching memory or sibling threads. -/
theorem wpOneStep_gettid {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETTID) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ∃ osTid : Tid,
                ⌜1 ≤ osTid ∧ osTid < Arm64.Process.PID_MAX_LIMIT ∧ (tid = mainTid ↔ osTid = mainTid)⌝ ∗
                ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 osTid })))) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hmain_iff : tid = mainTid ↔ os = mainTid := hc.1 tid os ts hl
  obtain ⟨hos_ge1, hos_lt, hts_raw⟩ := hc.2.1 tid os ts hl hrun
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb⌝ := by
    rw [← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrel_r := mtMachineRelProp_mono_right hrel
    have hrb_single := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel_r).2.1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
      have h1 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
        simpa [projectTid_atTid] using hrb_single
      exact h1.1
    exact ⟨hva, hsig, hmov, hfetch, hrb⟩
  refine (assert_pure_mt hagree).trans (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_GETTID := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 os), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let mkMs (sve' : SveState) : GhostMtState := ms.setThread tid (mkTs sve')
  have hms_raw : ∀ sve', (mkMs sve').ms = ms.ms.setThread os (mkTs sve') := fun sve' => by
    simp [mkMs, GhostMtState.setThread, hos_eq]
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os (mkTs sve') := fun ms'_raw => by
    unfold MtSvcStep
    have h1 : (SYS_GETTID == SYS_CLONE) = false := by decide
    have h2 : (SYS_GETTID == SYS_EXIT) = false := by decide
    have h3 : (SYS_GETTID == SYS_EXIT_GROUP) = false := by decide
    simp only [Program.pureMem, Program.pureWithSvc, hx8, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl
  have hstep1 : MtStep Program.pureMem ms.ms os (ms.ms.setThread os (mkTs ts.sve)) :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ms'_raw = ms.ms.setThread os (mkTs sve') := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', _, hsve_mp, rfl⟩
  let ts' := mkTs sve'
  let ms1 := mkMs sve'
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have hrb' : machineRegsOfThread ts' = { rb with x0 := BitVec.ofNat 64 os } := by
    rw [← hrb]; exact machineRegsOfThread_write_x0 ts (BitVec.ofNat 64 os) (ts.pc + 4#64) none
      ts.clearChildTid ts.status ts.futexWait sve'
  have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
    (f := atTid tid (fragRegs rb))
    (f' := atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 os }))
    hva (mtSigStateInv_setThread hsig hts rfl rfl)
    (fun f_frame _ _ hrel =>
      mtMachineRelProp_setThread_regs hts hrb' rfl rfl rfl rfl rfl f_frame hrel)
    (hdit := fun _ => mtDitRel_of_noDit_swap (atTid_dit_none tid _) (atTid_dit_none tid _)
      fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], rfl⟩
        · exact ⟨ts0, by simp [ms1, mkMs, GhostMtState.threads_setThread, h, ht0], rfl⟩)
    (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
    (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_swap (ms := ms) (ms' := ms1) rfl rfl
      (exclMonPreserved_setThread_none (ms := ms) (tid := tid) (ts' := ts') rfl) ff hhw)
  have hdrop :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) :=
    (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans Iris.BI.sep_comm.mp
  refine (hdrop.trans hupd).trans (Iris.BIUpdate.mono ?_)
  have hwf' : MtStateWf ms1 :=
    mtStateWf_setThread hwf hl hrun hawake (fun hnem => hwf.2.2.2.2.1 tid ts hnem hts) (fun _ h => h)
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    change match ms.shared.groupExit with | none => _ | some _ => _
    rw [hge]
    exact ⟨tid, ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], hrun⟩
  have htnpc : threadNextPc ms1 tid = some (pc + 4#64) :=
    threadNextPc_eq_some (ts := ts') hge (by simp [ms1, mkMs, ts', GhostMtState.threads_setThread]) hrun (by simp [ts', mkTs, hpc])
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    split
    · rfl
    · contradiction
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms_raw sve', ghostMtStepRel_setThread ms tid ts',
     Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_setThread rfl⟩),
     noFutexChange_setThread_awake hts hawake hawake⟩ ?_)
  rw [hite]
  refine Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
  exact mt_sep_pure_intro_l htnpc
    (Iris.BI.exists_intro_trans os (mt_sep_pure_intro_l ⟨hos_ge1, hos_lt, hmain_iff⟩ .rfl))

/-- `SYS_getpid` (`172`) on any thread `tid` at arbitrary mask `E`: returns `SIM_TID` (`1#64`)
    in `X0` and advances `PC` by 4. -/
theorem wpOneStep_getpid {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETPID) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := SIM_TID })))) := by
  have hraw : RawStepAt4 svc0Word pc (ownFrag (fragRegs rb)) (ownFrag (fragRegs { rb with x0 := SIM_TID })) := by
    refine rawStepAt4_of_det_svc halign .rfl fun s hrun hpc hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = SYS_GETPID := by
      rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
    let sDet := (s.writeReg64 Reg.x0 SIM_TID).advancePC
    refine ⟨sDet, ?_, ?_, hrun, by simp [sDet, CpuState.advancePC, CpuState.writeReg64, hpc],
      fragRegs { rb with x0 := SIM_TID }, ?_, trivial, .rfl⟩
    · intro sRaw hsRaw
      unfold Syscall.standard Arm64.Syscall.dispatch at hsRaw
      rw [hx8] at hsRaw
      exact hsRaw
    · exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    · intro bf hrel
      refine machineRelProp_update_regs (s := s) (s' := sDet) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
      simp only [sDet, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl
  have hwp := wpOneStep_of_rawStepAt4 (onExit := onExit) (tid := tid) (E := E) hraw
    (fun inst hdec ms ts hts _ _ => by
      rw [decode_svc0Word] at hdec; cases hdec
      rw [liftTidUPred_ownFrag]
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right).trans ?_
      refine (ownMtStateAuth_frag_agree ms _).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
      have hrb_single := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
        have h1 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
          simpa [projectTid_atTid] using hrb_single
        exact h1.1
      have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_GETPID := by
        rw [← MachineRegs.readReg64_ofState, hrb]; exact hnr
      rw [isNonMtSpecialInst_eq]
      have hne : (SYS_GETPID == SYS_RT_SIGACTION) = false := by decide
      exact Or.inr ⟨rfl, by rw [isMtSpecialSvc_eq, hx8, hne, Bool.false_and, Bool.or_false, isMtSpecialSyscall_eq]; decide⟩)
  simpa only [liftTidUPred_ownFrag] using hwp

/-- `SYS_set_tid_address` (`96`) on the main thread (`tid = mainTid`) at arbitrary mask `E`:
    registers `clearChildTid` to `X0`, returns `BitVec.ofNat 64 tid` in `X0`, and advances
    `PC` by 4. -/
theorem wpOneStep_set_tid_address {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (htid : tid = mainTid)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 tid })))) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hos_eq_tid : os = tid := by
    have hmain : os = mainTid := ((mtStateWf_coupled hwf).1 tid os ts hl).mp htid
    rw [hmain, htid]
  have hts_raw : ms.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hos_getD : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb⌝ := by
    rw [← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrel_r := mtMachineRelProp_mono_right hrel
    have hrb_single := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel_r).2.1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
      have h1 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
        simpa [projectTid_atTid] using hrb_single
      exact h1.1
    exact ⟨hva, hsig, hmov, hfetch, hrb⟩
  refine (assert_pure_mt hagree).trans (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_SET_TID_ADDRESS := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with
      regs := ts.regs.write 0#5 (BitVec.ofNat 64 tid)
      pc := ts.pc + 4#64
      clearChildTid :=
        if (ms.toThreadSingle ts).readReg64 Reg.x0 == 0#64 then none
        else some ((ms.toThreadSingle ts).readReg64 Reg.x0)
      exclMon := none
      sve := sve' }
  let mkMs (sve' : SveState) : GhostMtState := ms.setThread tid (mkTs sve')
  have hms_raw : ∀ sve', (mkMs sve').ms = ms.ms.setThread os (mkTs sve') := fun sve' => by
    simp [mkMs, GhostMtState.setThread, hos_getD]
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os (mkTs sve') := fun ms'_raw => by
    unfold MtSvcStep
    have h1 : (SYS_SET_TID_ADDRESS == SYS_CLONE) = false := by decide
    have h2 : (SYS_SET_TID_ADDRESS == SYS_EXIT) = false := by decide
    have h3 : (SYS_SET_TID_ADDRESS == SYS_EXIT_GROUP) = false := by decide
    have h4 : (SYS_SET_TID_ADDRESS == SYS_GETTID) = false := by decide
    simp only [Program.pureMem, Program.pureWithSvc, hx8, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hos_eq_tid]
    rfl
  have hstep1 : MtStep Program.pureMem ms.ms os (ms.ms.setThread os (mkTs ts.sve)) :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ms'_raw = ms.ms.setThread os (mkTs sve') := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', _, hsve_mp, rfl⟩
  let ts' := mkTs sve'
  let ms1 := mkMs sve'
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have hrb' : machineRegsOfThread ts' = { rb with x0 := BitVec.ofNat 64 tid } := by
    rw [← hrb]; exact machineRegsOfThread_write_x0 ts (BitVec.ofNat 64 tid) (ts.pc + 4#64) none
      (some ((ms.toThreadSingle ts).readReg64 Reg.x0)) ts.status ts.futexWait sve'
  have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
    (f := atTid tid (fragRegs rb))
    (f' := atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 tid }))
    hva (mtSigStateInv_setThread hsig hts rfl rfl)
    (fun f_frame _ _ hrel =>
      mtMachineRelProp_setThread_regs hts hrb' rfl rfl rfl rfl rfl f_frame hrel)
    (hdit := fun _ => mtDitRel_of_noDit_swap (atTid_dit_none tid _) (atTid_dit_none tid _)
      fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], rfl⟩
        · exact ⟨ts0, by simp [ms1, mkMs, GhostMtState.threads_setThread, h, ht0], rfl⟩)
    (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
    (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_swap (ms := ms) (ms' := ms1) rfl rfl
      (exclMonPreserved_setThread_none (ms := ms) (tid := tid) (ts' := ts') rfl) ff hhw)
  have hdrop :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) :=
    (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans Iris.BI.sep_comm.mp
  refine (hdrop.trans hupd).trans (Iris.BIUpdate.mono ?_)
  have hwf' : MtStateWf ms1 :=
    mtStateWf_setThread hwf hl hrun hawake (fun hnem => absurd htid hnem) (fun _ h => h)
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    change match ms.shared.groupExit with | none => _ | some _ => _
    rw [hge]
    exact ⟨tid, ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], hrun⟩
  have htnpc : threadNextPc ms1 tid = some (pc + 4#64) :=
    threadNextPc_eq_some (ts := ts') hge (by simp [ms1, mkMs, ts', GhostMtState.threads_setThread]) hrun (by simp [ts', mkTs, hpc])
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    split
    · rfl
    · contradiction
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms_raw sve', ghostMtStepRel_setThread ms tid ts',
     Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_setThread rfl⟩),
     noFutexChange_setThread_awake hts hawake hawake⟩ ?_)
  rw [hite]
  refine Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mt_sep_pure_intro_l htnpc .rfl) .rfl)

/-! ### Multi-Threaded `SYS_tgkill` (`131`) Rules -/

private theorem wpOneStep_tgkill_mtRetVal {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc retVal : BitVec 64} {rb : MachineRegs} {P : MtIProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TGKILL)
    (hstep_iff : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      MtStateWf ms → ms.shared.groupExit = none → ms.lthreads tid = some (os, ts) →
      ts.status = .Running → ts.pc = pc → ts.futexWait = none →
      machineRegsOfThread ts = rb →
      (iprop(P ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜∀ ms'_raw, MtTgkillStep Program.pureMem ms.ms os ts ms'_raw ↔ mtRetVal ms.ms os ts retVal ms'_raw⌝) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := retVal })) ∗ P)) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  obtain ⟨_, _, hts_raw⟩ := hc.2.1 tid os ts hl hrun
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb⌝ := by
    have hdrop :
        (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
                ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ∗ ownMtStateAuth ms) : MtIProp) ⊢
          iprop(ownMtStateAuth ms ∗
                ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word)) • atTid tid (fragRegs rb))) := by
      rw [ownMtFrag_op]
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left) .rfl).trans Iris.BI.sep_comm.mp
    refine (hdrop.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrel_r := mtMachineRelProp_mono_right hrel
    have hrb_single := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel_r).2.1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
      have h1 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
        simpa [projectTid_atTid] using hrb_single
      exact h1.1
    exact ⟨hva, hsig, hmov, hfetch, hrb⟩
  refine (assert_pure_mt hagree).trans (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb⟩ => ?_)
  have htg_pure :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜∀ ms'_raw, MtTgkillStep Program.pureMem ms.ms os ts ms'_raw ↔ mtRetVal ms.ms os ts retVal ms'_raw⌝ := by
    have hdropP :
        (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
                ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ∗ ownMtStateAuth ms) : MtIProp) ⊢
          iprop(P ∗ ownMtStateAuth ms) :=
      Iris.BI.sep_mono (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right) .rfl
    exact hdropP.trans (hstep_iff ms os ts hwf hge hl hrun hpc hawake hrb)
  refine (assert_pure_mt htg_pure).trans (mt_sep_pure_elim_l fun htg_iff => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_TGKILL := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with regs := ts.regs.write 0#5 retVal, pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let mkMs (sve' : SveState) : GhostMtState := ms.setThread tid (mkTs sve')
  have hms_raw : ∀ sve', (mkMs sve').ms = ms.ms.setThread os (mkTs sve') := fun sve' => by
    simp [mkMs, GhostMtState.setThread, hos_eq]
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os (mkTs sve') := fun ms'_raw => by
    unfold MtSvcStep
    have h1 : (SYS_TGKILL == SYS_CLONE) = false := by decide
    have h2 : (SYS_TGKILL == SYS_EXIT) = false := by decide
    have h3 : (SYS_TGKILL == SYS_EXIT_GROUP) = false := by decide
    have h4 : (SYS_TGKILL == SYS_GETTID) = false := by decide
    have h5 : (SYS_TGKILL == SYS_SET_TID_ADDRESS) = false := by decide
    have h6 : (SYS_TGKILL == SYS_FUTEX) = false := by decide
    simp only [Program.pureMem, Program.pureWithSvc, hx8, h1, h2, h3, h4, h5, h6,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact htg_iff ms'_raw
  have hstep1 : MtStep Program.pureMem ms.ms os (ms.ms.setThread os (mkTs ts.sve)) :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ms'_raw = ms.ms.setThread os (mkTs sve') := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', _, hsve_mp, rfl⟩
  let ts' := mkTs sve'
  let ms1 := mkMs sve'
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have hrb' : machineRegsOfThread ts' = { rb with x0 := retVal } := by
    rw [← hrb]; exact machineRegsOfThread_write_x0 ts retVal (ts.pc + 4#64) none
      ts.clearChildTid ts.status ts.futexWait sve'
  have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
    (f := atTid tid (fragRegs rb))
    (f' := atTid tid (fragRegs { rb with x0 := retVal }))
    hva (mtSigStateInv_setThread hsig hts rfl rfl)
    (fun f_frame _ _ hrel =>
      mtMachineRelProp_setThread_regs hts hrb' rfl rfl rfl rfl rfl f_frame hrel)
    (hdit := fun _ => mtDitRel_of_noDit_swap (atTid_dit_none tid _) (atTid_dit_none tid _)
      fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], rfl⟩
        · exact ⟨ts0, by simp [ms1, mkMs, GhostMtState.threads_setThread, h, ht0], rfl⟩)
    (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
    (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_swap (ms := ms) (ms' := ms1) rfl rfl
      (exclMonPreserved_setThread_none (ms := ms) (tid := tid) (ts' := ts') rfl) ff hhw)
  have hre :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗ P) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
    calc (iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗ P) ∗ ownMtStateAuth ms) : MtIProp)
        ⊢ iprop(ownMtStateAuth ms ∗ (ownMtFrag (atTid tid (fragRegs rb)) ∗ P)) := Iris.BI.sep_comm.mp
      _ ⊢ iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗ P) := Iris.BI.sep_assoc.mpr
  refine (hre.trans ((Iris.BI.sep_mono hupd .rfl).trans Iris.bupd_frame_right)).trans (Iris.BIUpdate.mono ?_)
  have hwf' : MtStateWf ms1 :=
    mtStateWf_setThread hwf hl hrun hawake (fun hnem => hwf.2.2.2.2.1 tid ts hnem hts) (fun _ h => h)
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    change match ms.shared.groupExit with | none => _ | some _ => _
    rw [hge]
    exact ⟨tid, ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], hrun⟩
  have htnpc : threadNextPc ms1 tid = some (pc + 4#64) :=
    threadNextPc_eq_some (ts := ts') hge (by simp [ms1, mkMs, ts', GhostMtState.threads_setThread]) hrun (by simp [ts', mkTs, hpc])
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    split
    · rfl
    · contradiction
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms_raw sve', ghostMtStepRel_setThread ms tid ts',
     Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_setThread rfl⟩),
     noFutexChange_setThread_awake hts hawake hawake⟩ ?_)
  rw [hite]
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mt_sep_pure_intro_l htnpc .rfl) .rfl)

/-- `SYS_tgkill` (`131`) with non-positive `tgid` (`X0[31:0] ≤s 0`) or non-positive `targetTid`
    (`X1[31:0] ≤s 0`) on any thread `tid` at arbitrary mask `E`: returns `-EINVAL` (`-22`) in
    `X0` and advances `PC` by 4 without modifying memory or signal state. -/
theorem wpOneStep_tgkill_einval {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TGKILL)
    (heinv : ((rb.x0.truncate 32).sle 0#32 || (rb.x1.truncate 32).sle 0#32) = true) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := -EINVAL })))) := by
  have h := wpOneStep_tgkill_mtRetVal (onExit := onExit) (tid := tid) (E := E)
    (pc := pc) (retVal := -EINVAL) (rb := rb) (P := iprop(emp)) halign hnr
    (fun ms os ts _ _ _ _ _ _ hrb => Iris.BI.pure_intro fun ms'_raw => by
      have hx0 : ts.regs.read 0#5 = rb.x0 := congrArg MachineRegs.x0 hrb
      have hx1 : ts.regs.read 1#5 = rb.x1 := congrArg MachineRegs.x1 hrb
      have hcond : ((rb.x1.truncate 32).sle 0#32 || (rb.x0.truncate 32).sle 0#32) = true := by
        rw [Bool.or_comm]; exact heinv
      simp only [MtTgkillStep, hx0, hx1, hcond, ↓reduceIte])
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr).trans (h.trans (wpOneStep_mono fun _ => ?_))
  exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp

/-- `SYS_tgkill` (`131`) self-liveness probe (`tgid = mainTid`, `targetTid = mainTid`, `sig = 0`)
    on the main thread (`tid = mainTid`) at arbitrary mask `E`: since the main thread is currently
    `.Running`, returns `0#64` in `X0` and advances `PC` by 4 without modifying memory or signal state. -/
theorem wpOneStep_tgkill_probe_self {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (htid : tid = mainTid)
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = BitVec.ofNat 32 mainTid)
    (htargetPos : (rb.x1.truncate 32).sle 0#32 = false)
    (htargetSelf : (rb.x1.truncate 32).toNat = tid)
    (hsig : rb.x2.truncate 32 = 0#32) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := 0#64 })))) := by
  have h := wpOneStep_tgkill_mtRetVal (onExit := onExit) (tid := tid) (E := E)
    (pc := pc) (retVal := 0#64) (rb := rb) (P := iprop(emp)) halign hnr
    (fun ms os ts hwf _ hl hrun _ _ hrb => Iris.BI.pure_intro fun ms'_raw => by
      have hos : os = mainTid := ((mtStateWf_coupled hwf).1 tid os ts hl).mp htid
      have hts_raw : ms.ms.threads mainTid = some ts := by
        rw [← hos]; exact ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
      have hx0 : ts.regs.read 0#5 = rb.x0 := congrArg MachineRegs.x0 hrb
      have hx1 : ts.regs.read 1#5 = rb.x1 := congrArg MachineRegs.x1 hrb
      have hx2 : ts.regs.read 2#5 = rb.x2 := congrArg MachineRegs.x2 hrb
      have htgidSle : (BitVec.ofNat 32 mainTid).sle 0#32 = false := by decide
      have hrunNe : (ExecStatus.Running != ExecStatus.Running) = false := by decide
      have hsigChk : ((0#32 : BitVec 32).slt 0#32 || decide ((0#32 : BitVec 32).toNat > 64)) = false := by decide
      have htargetMain : (rb.x1.truncate 32).toNat = mainTid := htargetSelf.trans htid
      simp only [MtTgkillStep, hx0, hx1, hx2, htgid, htargetPos, htgidSle, htargetMain, hts_raw, hrun,
        hrunNe, hsig, hsigChk, Bool.or_self, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte,
        beq_self_eq_true])
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr).trans (h.trans (wpOneStep_mono fun _ => ?_))
  exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp

/-- `SYS_tgkill` (`131`) sending unmasked `SIGURG` (`23`) to the main thread (`tgid = mainTid`,
    `targetTid = mainTid`) when `sa LINUX_SIGURG` has disposition `SIG_DFL` or `SIG_IGN`: drops the
    signal silently, returns `0#64` in `X0`, advances `PC` by 4, and preserves `fragSigActions sa`
    and `fragSigMask sm`. -/
theorem wpOneStep_tgkill_sigurg_ignore_self {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {sa : BitVec 32 → SigAction} {sm : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (htid : tid = mainTid)
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = BitVec.ofNat 32 mainTid)
    (htargetPos : (rb.x1.truncate 32).sle 0#32 = false)
    (htargetSelf : (rb.x1.truncate 32).toNat = tid)
    (hsig : rb.x2.truncate 32 = LINUX_SIGURG)
    (hdisp : (sa LINUX_SIGURG).handler = SIG_DFL ∨ (sa LINUX_SIGURG).handler = SIG_IGN)
    (hunmasked : (sm &&& sigMaskBit LINUX_SIGURG) = 0#64) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragSigActions sa)) ∗
          ownMtFrag (atTid tid (fragSigMask sm))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := 0#64 })) ∗
              ownMtFrag (atTid tid (fragSigActions sa)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)))) :=
  wpOneStep_tgkill_mtRetVal (onExit := onExit) (tid := tid) (E := E)
    (pc := pc) (retVal := 0#64) (rb := rb)
    (P := iprop(ownMtFrag (atTid tid (fragSigActions sa)) ∗ ownMtFrag (atTid tid (fragSigMask sm))))
    halign hnr
    (fun ms os ts hwf _ hl hrun _ _ hrb => by
      have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
      have hos : os = mainTid := ((mtStateWf_coupled hwf).1 tid os ts hl).mp htid
      have hts_raw : ms.ms.threads mainTid = some ts := by
        rw [← hos]; exact ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
      rw [← ownMtFrag_op]
      refine (Iris.BI.sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ ms'_raw => ?_)
      have hr_sa_sm : MachineRelProp (ms.toThreadSingle ts) (fragSigActions sa • fragSigMask sm) := by
        have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
        rw [projectTid_op, projectTid_atTid, projectTid_atTid] at h1
        exact h1
      have hr_sa : MachineRelProp (ms.toThreadSingle ts) (fragSigActions sa) :=
        machineRelProp_mono hr_sa_sm ⟨_, rfl⟩
      have hsa : ms.shared.sigActions = sa := hr_sa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hr_sm : MachineRelProp (ms.toThreadSingle ts) (fragSigMask sm) :=
        machineRelProp_mono hr_sa_sm ⟨_, Iris.ORA.comm⟩
      have hsm : ts.sigMask = sm := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsm0, _⟩ := hr_sm
        exact hsm0
      have hx0 : ts.regs.read 0#5 = rb.x0 := congrArg MachineRegs.x0 hrb
      have hx1 : ts.regs.read 1#5 = rb.x1 := congrArg MachineRegs.x1 hrb
      have hx2 : ts.regs.read 2#5 = rb.x2 := congrArg MachineRegs.x2 hrb
      have htgidSle : (BitVec.ofNat 32 mainTid).sle 0#32 = false := by decide
      have hrunNe : (ExecStatus.Running != ExecStatus.Running) = false := by decide
      have hsigChk : (LINUX_SIGURG.slt 0#32 || decide (LINUX_SIGURG.toNat > 64)) = false := by decide
      have hsigNe0 : (LINUX_SIGURG == 0#32) = false := by decide
      have hsigNeAbrt : (LINUX_SIGURG == LINUX_SIGABRT) = false := by decide
      have hstd : isStdSig LINUX_SIGURG = true := by decide
      have hign : isSigIgnoredByAction LINUX_SIGURG (sa LINUX_SIGURG) = true := by
        unfold isSigIgnoredByAction
        rcases hdisp with h | h <;> (rw [h]; decide)
      have htargetMain : (rb.x1.truncate 32).toNat = mainTid := htargetSelf.trans htid
      simp only [MtTgkillStep, hx0, hx1, hx2, htgid, htargetPos, htgidSle, htargetMain, hts_raw, hrun,
        hrunNe, hsig, hsigChk, hsigNe0, hsigNeAbrt, hstd, hsa, hign, hsm, hunmasked,
        Bool.or_self, Bool.false_eq_true, Bool.false_and, Bool.and_self, bne_self_eq_false,
        ↓reduceIte, beq_self_eq_true])

/-! ### Multi-Waiter `FUTEX_WAKE` & Blocking `FUTEX_WAIT` Helpers -/

private theorem machineRegsOfThread_write_x0_wake (ts : ThreadState) (sve' : SveState) :
    machineRegsOfThread { ts with
        regs := ts.regs.write 0#5 0#64
        pc := ts.pc + 4#64
        futexWait := none
        exclMon := none
        sve := sve' } =
      { machineRegsOfThread ts with x0 := 0#64 } := by
  unfold machineRegsOfThread MachineRegs.ofState MtState.toThreadSingle
  simp [RegFile.read, RegFile.write]

private theorem execStatus_beq_running_iff_steps (s : ExecStatus) :
    (s == .Running) = true ↔ s = .Running := by
  cases s with
  | Running => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- Logical thread `k` is a live thread whose OS TID appears in `woken`. -/
private def isWokenLtid (ms : GhostMtState) (woken : List Tid) (k : Tid) : Bool :=
  match ms.lthreads k with
  | some (o, wts) => wts.status == .Running && decide (o ∈ woken)
  | none => false

/-- Product of `atTid t (fragRegs (machineRegsOfThread wts))` for all `1 ≤ t < k` with `isWokenLtid ms woken t`. -/
private noncomputable def wokenPreFrag (ms : GhostMtState) (woken : List Tid) : Nat → MtMachineFrag
  | 0 => {}
  | 1 => {}
  | k + 1 =>
    wokenPreFrag ms woken k •
    (if isWokenLtid ms woken k then
      match ms.threads k with
      | some wts => atTid k (fragRegs (machineRegsOfThread wts))
      | none => {}
    else {})

/-- Product of `atTid t (fragRegs { machineRegsOfThread wts with x0 := 0#64 })` for all `1 ≤ t < k`
    with `isWokenLtid ms woken t`. -/
private noncomputable def wokenPostFrag (ms : GhostMtState) (woken : List Tid) : Nat → MtMachineFrag
  | 0 => {}
  | 1 => {}
  | k + 1 =>
    wokenPostFrag ms woken k •
    (if isWokenLtid ms woken k then
      match ms.threads k with
      | some wts => atTid k (fragRegs { machineRegsOfThread wts with x0 := 0#64 })
      | none => {}
    else {})

private theorem wokenPreFrag_linux (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPreFrag ms woken k).linux = {} := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPreFrag ms woken (m' + 1)).linux • _ = {}
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> exact UORA.unit_left_id
      · exact UORA.unit_left_id

private theorem wokenPostFrag_linux (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPostFrag ms woken k).linux = {} := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPostFrag ms woken (m' + 1)).linux • _ = {}
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> exact UORA.unit_left_id
      · exact UORA.unit_left_id

private theorem wokenPreFrag_rxStage (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPreFrag ms woken k).rxStage = fun _ => none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      funext a
      change (wokenPreFrag ms woken (m' + 1)).rxStage a • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPostFrag_rxStage (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPostFrag ms woken k).rxStage = fun _ => none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      funext a
      change (wokenPostFrag ms woken (m' + 1)).rxStage a • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPreFrag_zvaGranule (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPreFrag ms woken k).zvaGranule = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPreFrag ms woken (m' + 1)).zvaGranule • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPostFrag_zvaGranule (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPostFrag ms woken k).zvaGranule = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPostFrag ms woken (m' + 1)).zvaGranule • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPreFrag_cpuBits (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPreFrag ms woken k).cpuBits = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPreFrag ms woken (m' + 1)).cpuBits • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPostFrag_cpuBits (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPostFrag ms woken k).cpuBits = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPostFrag ms woken (m' + 1)).cpuBits • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPreFrag_cacheLine (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPreFrag ms woken k).cacheLine = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPreFrag ms woken (m' + 1)).cacheLine • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem wokenPostFrag_cacheLine (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    (wokenPostFrag ms woken k).cacheLine = none := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change (wokenPostFrag ms woken (m' + 1)).cacheLine • _ = none
      rw [ih]
      split
      · cases ms.threads (m' + 1) <;> rfl
      · rfl

private theorem tcf_unit_left (x : ThreadCpuFrag) : ({} : ThreadCpuFrag) • x = x := UORA.unit_left_id
private theorem tcf_unit_right (x : ThreadCpuFrag) : x • ({} : ThreadCpuFrag) = x := ORA.comm.trans UORA.unit_left_id

private theorem wokenPreFrag_threads (ms : GhostMtState) (woken : List Tid) (k t : Nat) :
    (wokenPreFrag ms woken k).threads t =
      if 1 ≤ t ∧ t < k ∧ isWokenLtid ms woken t = true then
        match ms.threads t with
        | some wts => toThreadCpu (fragRegs (machineRegsOfThread wts))
        | none => {}
      else {} := by
  induction k with
  | zero =>
    have hne : ¬(1 ≤ t ∧ t < 0 ∧ isWokenLtid ms woken t = true) := by omega
    simp only [hne, ↓reduceIte]; rfl
  | succ m ih =>
    cases m with
    | zero =>
      have hne : ¬(1 ≤ t ∧ t < 1 ∧ isWokenLtid ms woken t = true) := by omega
      simp only [hne, ↓reduceIte]; rfl
    | succ m' =>
      change ORA.op ((wokenPreFrag ms woken (m' + 1)).threads t)
        ((if isWokenLtid ms woken (m' + 1) then
            match ms.threads (m' + 1) with
            | some wts => atTid (m' + 1) (fragRegs (machineRegsOfThread wts))
            | none => {}
          else {}).threads t) = _
      rw [ih]
      by_cases heq : t = m' + 1
      · subst heq
        have hlt_f : ¬(1 ≤ m' + 1 ∧ m' + 1 < m' + 1 ∧ isWokenLtid ms woken (m' + 1) = true) := by omega
        simp only [hlt_f, ↓reduceIte]
        rw [tcf_unit_left]
        by_cases hmem : isWokenLtid ms woken (m' + 1) = true
        · have hcond : 1 ≤ m' + 1 ∧ m' + 1 < m' + 1 + 1 ∧ isWokenLtid ms woken (m' + 1) = true :=
            ⟨by omega, by omega, hmem⟩
          simp only [hmem, hcond, ↓reduceIte]
          cases ms.threads (m' + 1) with
          | none => rfl
          | some wts => simp [atTid]
        · simp [hmem]
      · have hright :
            (if isWokenLtid ms woken (m' + 1) then
              match ms.threads (m' + 1) with
              | some wts => atTid (m' + 1) (fragRegs (machineRegsOfThread wts))
              | none => {}
            else {}).threads t = {} := by
          split
          · cases ms.threads (m' + 1) with
            | none => rfl
            | some wts => simp [atTid, heq]
          · rfl
        rw [hright, tcf_unit_right]
        have hiff : (1 ≤ t ∧ t < m' + 1 ∧ isWokenLtid ms woken t = true) ↔
            (1 ≤ t ∧ t < m' + 1 + 1 ∧ isWokenLtid ms woken t = true) := by
          constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
        simp [hiff]

private theorem wokenPostFrag_threads (ms : GhostMtState) (woken : List Tid) (k t : Nat) :
    (wokenPostFrag ms woken k).threads t =
      if 1 ≤ t ∧ t < k ∧ isWokenLtid ms woken t = true then
        match ms.threads t with
        | some wts => toThreadCpu (fragRegs { machineRegsOfThread wts with x0 := 0#64 })
        | none => {}
      else {} := by
  induction k with
  | zero =>
    have hne : ¬(1 ≤ t ∧ t < 0 ∧ isWokenLtid ms woken t = true) := by omega
    simp only [hne, ↓reduceIte]; rfl
  | succ m ih =>
    cases m with
    | zero =>
      have hne : ¬(1 ≤ t ∧ t < 1 ∧ isWokenLtid ms woken t = true) := by omega
      simp only [hne, ↓reduceIte]; rfl
    | succ m' =>
      change ORA.op ((wokenPostFrag ms woken (m' + 1)).threads t)
        ((if isWokenLtid ms woken (m' + 1) then
            match ms.threads (m' + 1) with
            | some wts => atTid (m' + 1) (fragRegs { machineRegsOfThread wts with x0 := 0#64 })
            | none => {}
          else {}).threads t) = _
      rw [ih]
      by_cases heq : t = m' + 1
      · subst heq
        have hlt_f : ¬(1 ≤ m' + 1 ∧ m' + 1 < m' + 1 ∧ isWokenLtid ms woken (m' + 1) = true) := by omega
        simp only [hlt_f, ↓reduceIte]
        rw [tcf_unit_left]
        by_cases hmem : isWokenLtid ms woken (m' + 1) = true
        · have hcond : 1 ≤ m' + 1 ∧ m' + 1 < m' + 1 + 1 ∧ isWokenLtid ms woken (m' + 1) = true :=
            ⟨by omega, by omega, hmem⟩
          simp only [hmem, hcond, ↓reduceIte]
          cases ms.threads (m' + 1) with
          | none => rfl
          | some wts => simp [atTid]
        · simp [hmem]
      · have hright :
            (if isWokenLtid ms woken (m' + 1) then
              match ms.threads (m' + 1) with
              | some wts => atTid (m' + 1) (fragRegs { machineRegsOfThread wts with x0 := 0#64 })
              | none => {}
            else {}).threads t = {} := by
          split
          · cases ms.threads (m' + 1) with
            | none => rfl
            | some wts => simp [atTid, heq]
          · rfl
        rw [hright, tcf_unit_right]
        have hiff : (1 ≤ t ∧ t < m' + 1 ∧ isWokenLtid ms woken t = true) ↔
            (1 ≤ t ∧ t < m' + 1 + 1 ∧ isWokenLtid ms woken t = true) := by
          constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
        simp [hiff]

private theorem mtTpidrDiscardOnly_wokenPostFrag (ms : GhostMtState) (woken : List Tid) (k : Nat) :
    MtTpidrDiscardOnly (wokenPostFrag ms woken k) := by
  intro t
  rw [wokenPostFrag_threads]
  split
  · cases ms.threads t with
    | none => trivial
    | some _ => change TpidrDiscardOnly none; trivial
  · trivial

private theorem isWokenLtid_spec {ms : GhostMtState} {uaddr : BitVec 64}
    {woken : List Tid} {wokenSves : Tid → SveState} {t : Tid}
    (hc : GhostMtState.Coupled ms)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen)
    (hmem : isWokenLtid ms woken t = true) :
    ∃ o wts, ms.lthreads t = some (o, wts) ∧ ms.threads t = some wts ∧
      o ∈ woken ∧ wts.status = .Running ∧ wts.futexWait = some uaddr := by
  unfold isWokenLtid at hmem
  cases hl : ms.lthreads t with
  | none => rw [hl] at hmem; cases hmem
  | some p =>
    rcases p with ⟨o, wts⟩
    have hmem' : (wts.status == .Running && decide (o ∈ woken)) = true := by simpa [hl] using hmem
    have hpair := (Bool.and_eq_true _ _).mp hmem'
    have hrun : wts.status = .Running := (execStatus_beq_running_iff_steps wts.status).mp hpair.1
    have ho : o ∈ woken := of_decide_eq_true hpair.2
    have hraw := (hc.2.1 t o wts hl hrun).2.2
    obtain ⟨wts0, hwts0, _, hwfw0, _⟩ := hwoken o ho
    rw [hraw] at hwts0; cases hwts0
    exact ⟨o, wts, rfl, by simp [GhostMtState.threads, hl], ho, hrun, hwfw0⟩

private theorem wakeThreads_threads_eq (ms : GhostMtState) (tid : Tid) (parentTs : ThreadState)
    (woken : List Tid) (wokenSves : Tid → SveState) (t : Tid) :
    (ms.wakeThreads tid parentTs woken wokenSves).threads t =
      if t == tid then some parentTs
      else match ms.lthreads t with
        | none => none
        | some (o, wts) =>
          if wts.status == .Running && decide (o ∈ woken) then
            some { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64,
                            futexWait := none, exclMon := none, sve := wokenSves o }
          else some wts := by
  unfold GhostMtState.threads GhostMtState.wakeThreads
  by_cases h : t = tid
  · subst h; simp
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    cases hl : ms.lthreads t with
    | none => simp
    | some p =>
      rcases p with ⟨o, wts⟩
      by_cases hc : (wts.status == .Running && decide (o ∈ woken)) = true <;> simp [hc]

private theorem blockedRegsPool_split_woken {ms : GhostMtState} {tid : Tid} {ts parentTs : ThreadState}
    {uaddr : BitVec 64} {woken : List Tid} {wokenSves : Tid → SveState} {k : Nat}
    (hc : GhostMtState.Coupled ms)
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none) (hp_awake : parentTs.futexWait = none)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen) :
    blockedRegsPool ms k ⊢
      iprop(blockedRegsPool (ms.wakeThreads tid parentTs woken wokenSves) k ∗
            ownMtFrag (wokenPreFrag ms woken k)) := by
  let ms1 := ms.wakeThreads tid parentTs woken wokenSves
  induction k with
  | zero =>
    have h0 : blockedRegsPool ms 0 = blockedRegsPool ms1 0 :=
      blockedRegsPool_congr fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)
    rw [h0]; change blockedRegsPool ms1 0 ⊢ iprop(blockedRegsPool ms1 0 ∗ ownMtFrag {})
    rw [ownMtFrag_unit]; exact Iris.BI.sep_emp.mpr
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : blockedRegsPool ms 1 = blockedRegsPool ms1 1 :=
        blockedRegsPool_congr fun _ h1 hlt => absurd hlt (Nat.not_lt.mpr h1)
      rw [h1]; change blockedRegsPool ms1 1 ⊢ iprop(blockedRegsPool ms1 1 ∗ ownMtFrag {})
      rw [ownMtFrag_unit]; exact Iris.BI.sep_emp.mpr
    | succ m' =>
      rw [blockedRegsPool_succ_succ, blockedRegsPool_succ_succ]
      change iprop(blockedRegsPool ms (m' + 1) ∗ blockedRegOfThread ms (m' + 1)) ⊢
        iprop((blockedRegsPool ms1 (m' + 1) ∗ blockedRegOfThread ms1 (m' + 1)) ∗
              ownMtFrag (wokenPreFrag ms woken (m' + 1) •
                (if isWokenLtid ms woken (m' + 1) then
                  match ms.threads (m' + 1) with
                  | some wts => atTid (m' + 1) (fragRegs (machineRegsOfThread wts))
                  | none => {}
                else {})))
      rw [ownMtFrag_op]
      have hre : ∀ A B C D : MtIProp, iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) := fun A B C D => by
        calc iprop((A ∗ B) ∗ (C ∗ D))
            ⊢ iprop(A ∗ (B ∗ (C ∗ D))) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop(A ∗ ((C ∗ B) ∗ D)) := Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))
          _ ⊢ iprop(A ∗ (C ∗ (B ∗ D))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
          _ ⊢ iprop((A ∗ C) ∗ (B ∗ D)) := Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono ih ?_).trans (hre _ _ _ _)
      by_cases hmem : isWokenLtid ms woken (m' + 1) = true
      · obtain ⟨o, wts, hlt_w, hwts, ho, hwrun, hwfw⟩ := isWokenLtid_spec hc hwoken hmem
        have hne_tid : m' + 1 ≠ tid := by
          intro heq; subst heq; rw [hts] at hwts; cases hwts; rw [hawake] at hwfw; cases hwfw
        have hpre : blockedRegOfThread ms (m' + 1) =
            ownMtFrag (atTid (m' + 1) (fragRegs (machineRegsOfThread wts))) := by
          rw [blockedRegOfThread_eq]; simp only [hwts, hwrun, hwfw, Option.isSome_some, Bool.and_true]; rfl
        have hpost : blockedRegOfThread ms1 (m' + 1) = iprop(emp) := by
          rw [blockedRegOfThread_eq, wakeThreads_threads_eq]
          have hcond : (wts.status == .Running && decide (o ∈ woken)) = true := by
            simp [hwrun, ho]; rfl
          simp [beq_false_of_ne hne_tid, hlt_w, hcond]
        rw [hpre, hpost]
        simp only [hmem, hwts, ↓reduceIte]
        exact Iris.BI.emp_sep.mpr
      · have hsame : blockedRegOfThread ms (m' + 1) = blockedRegOfThread ms1 (m' + 1) := by
          rw [blockedRegOfThread_eq, blockedRegOfThread_eq, wakeThreads_threads_eq]
          by_cases hteq : m' + 1 = tid
          · subst hteq; simp [hts, hawake, hp_awake]
          · simp only [beq_false_of_ne hteq, Bool.false_eq_true, ↓reduceIte]
            unfold isWokenLtid at hmem
            cases hl : ms.lthreads (m' + 1) with
            | none => simp [GhostMtState.threads, hl]
            | some p =>
              rcases p with ⟨o, wts⟩
              rw [hl] at hmem
              simp [GhostMtState.threads, hl, hmem]
        rw [hsame]
        have hmemF : isWokenLtid ms woken (m' + 1) = false := Bool.eq_false_iff.mpr hmem
        simp only [hmemF, Bool.false_eq_true, ↓reduceIte]
        rw [ownMtFrag_unit]; exact Iris.BI.sep_emp.mpr

private theorem ownMtFrag_wokenPostFrag_to_wokenRegsPool {ms : GhostMtState} {tid : Tid}
    {ts parentTs : ThreadState} {uaddr : BitVec 64} {woken : List Tid} {wokenSves : Tid → SveState}
    {k : Nat}
    (hc : GhostMtState.Coupled ms)
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen) :
    ownMtFrag (wokenPostFrag ms woken k) ⊢
      wokenRegsPool ms (ms.wakeThreads tid parentTs woken wokenSves) tid k := by
  let ms1 := ms.wakeThreads tid parentTs woken wokenSves
  induction k with
  | zero =>
    exact (Iris.BI.affine (PROP := MtIProp)).trans
      (wokenRegsPool_trivial fun _ _ hlt _ => absurd hlt (Nat.not_lt_zero _))
  | succ m ih =>
    cases m with
    | zero =>
      exact (Iris.BI.affine (PROP := MtIProp)).trans
        (wokenRegsPool_trivial fun _ h1 hlt _ => absurd hlt (Nat.not_lt.mpr h1))
    | succ m' =>
      rw [wokenRegsPool_succ_succ]
      change ownMtFrag (wokenPostFrag ms woken (m' + 1) •
        (if isWokenLtid ms woken (m' + 1) then
          match ms.threads (m' + 1) with
          | some wts => atTid (m' + 1) (fragRegs { machineRegsOfThread wts with x0 := 0#64 })
          | none => {}
        else {})) ⊢ iprop(wokenRegsPool ms ms1 tid (m' + 1) ∗ wokenRegOfThread ms ms1 tid (m' + 1))
      rw [ownMtFrag_op]
      refine Iris.BI.sep_mono ih ?_
      by_cases hmem : isWokenLtid ms woken (m' + 1) = true
      · obtain ⟨o, wts, hlt_w, hwts, ho, hwrun, hwfw⟩ := isWokenLtid_spec hc hwoken hmem
        have hne_tid : m' + 1 ≠ tid := by
          intro heq; subst heq; rw [hts] at hwts; cases hwts; rw [hawake] at hwfw; cases hwfw
        simp only [hmem, hwts, ↓reduceIte]
        rw [wokenRegOfThread_eq, wakeThreads_threads_eq]
        have hcond : (wts.status == .Running && decide (o ∈ woken)) = true := by
          simp [hwrun, ho]; rfl
        simp only [hne_tid, ↓reduceIte, beq_false_of_ne hne_tid, Bool.false_eq_true, hlt_w, hcond, hwts]
        rw [machineRegsOfThread_write_x0_wake]
        simp only [hwrun, hwfw, Option.isSome_some, Option.isNone_none, Bool.and_true]
        have hcond2 : (ExecStatus.Running == ExecStatus.Running &&
            ExecStatus.Running == ExecStatus.Running) = true := by decide
        simp only [hcond2, ↓reduceIte]
        exact .rfl
      · have hmemF : isWokenLtid ms woken (m' + 1) = false := Bool.eq_false_iff.mpr hmem
        simp only [hmemF, Bool.false_eq_true, ↓reduceIte]
        have hemp : wokenRegOfThread ms ms1 tid (m' + 1) = iprop(emp) := by
          rw [wokenRegOfThread_eq]
          by_cases hteq : m' + 1 = tid
          · simp [hteq]
          · simp only [hteq, ↓reduceIte, ms1, wakeThreads_threads_eq, beq_false_of_ne hteq, Bool.false_eq_true]
            unfold isWokenLtid at hmemF
            cases hl : ms.lthreads (m' + 1) with
            | none => simp [GhostMtState.threads, hl]
            | some p =>
              rcases p with ⟨o, wts⟩
              simp only [hl] at hmemF
              simp only [GhostMtState.threads, hl, Option.map_some, hmemF, Bool.false_eq_true, ↓reduceIte]
              cases hfw : wts.futexWait <;> simp []
        rw [hemp]
        exact Iris.BI.affine (PROP := MtIProp)

private theorem mtMachineRelProp_futex_wake {ms : GhostMtState} {tid : Tid}
    {ts parentTs : ThreadState} {rb : MachineRegs} {uaddr : BitVec 64}
    {woken : List Tid} {wokenSves : Tid → SveState}
    (hwf : MtStateWf ms) (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none)
    (hp_rb : machineRegsOfThread parentTs = { rb with x0 := BitVec.ofNat 64 woken.length })
    (hp_tp : parentTs.tpidrEl0 = ts.tpidrEl0)
    (hp_ef : parentTs.exclFails = ts.exclFails)
    (hp_sas : parentTs.sigAltStack = ts.sigAltStack)
    (hp_sm : parentTs.sigMask = ts.sigMask)
    (hp_sp : parentTs.sigPending = ts.sigPending)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen)
    (f_frame : MtMachineFrag)
    (hrel : MtMachineRelProp ms
      ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame)) :
    MtMachineRelProp (ms.wakeThreads tid parentTs woken wokenSves)
      ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid) • f_frame) := by
  let ms1 := ms.wakeThreads tid parentTs woken wokenSves
  have hc := mtStateWf_coupled hwf
  have htid_not_mem : isWokenLtid ms woken tid ≠ true := by
    intro hmem
    obtain ⟨_, wts, _, hwts, _, _, hwfw⟩ := isWokenLtid_spec hc hwoken hmem
    rw [hts] at hwts; cases hwts; rw [hawake] at hwfw; cases hwfw
  have hlin_pre : (atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid).linux = {} := by
    change ({} : LinuxMemFrag) • (wokenPreFrag ms woken ms.nextTid).linux = {}
    rw [wokenPreFrag_linux]; exact UORA.unit_left_id
  have hlin_post : (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
      wokenPostFrag ms woken ms.nextTid).linux = {} := by
    change ({} : LinuxMemFrag) • (wokenPostFrag ms woken ms.nextTid).linux = {}
    rw [wokenPostFrag_linux]; exact UORA.unit_left_id
  rcases hrel with ⟨hT, hSh, hL, hIc, hZva, hCl, hCpu⟩
  have hlin_eq :
      ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid) • f_frame).linux =
      ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).linux := by
    change (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid).linux • f_frame.linux =
      (atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid).linux • f_frame.linux
    rw [hlin_pre, hlin_post]
  have hrx_eq :
      ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid) • f_frame).rxStage =
      ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).rxStage := by
    funext a
    simp only [MtMachineFrag.op_rxStage, wokenPreFrag_rxStage, wokenPostFrag_rxStage]
    rfl
  have hzva_eq :
      ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid) • f_frame).zvaGranule =
      ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).zvaGranule := by
    simp only [MtMachineFrag.op_zvaGranule, wokenPreFrag_zvaGranule, wokenPostFrag_zvaGranule]
    rfl
  have hcl_eq :
      ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid) • f_frame).cacheLine =
      ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).cacheLine := by
    simp only [MtMachineFrag.op_cacheLine, wokenPreFrag_cacheLine, wokenPostFrag_cacheLine]
    rfl
  have hcpu_eq :
      ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
        wokenPostFrag ms woken ms.nextTid) • f_frame).cpuBits =
      ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).cpuBits := by
    simp only [MtMachineFrag.op_cpuBits, wokenPreFrag_cpuBits, wokenPostFrag_cpuBits]
    rfl
  refine ⟨fun t hne_f => ?_, hlin_eq ▸ hSh, ?_, ?_, hzva_eq ▸ hZva, hcl_eq ▸ hCl, hcpu_eq ▸ hCpu⟩
  · -- Per-thread `ThreadCpuRel`
    by_cases ht : t = tid
    · subst ht
      have htf_pre : ((atTid t (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).threads t =
          toThreadCpu (fragRegs rb) • f_frame.threads t := by
        have hw0 : (wokenPreFrag ms woken ms.nextTid).threads t = {} := by
          rw [wokenPreFrag_threads]; simp [htid_not_mem]
        have ha0 : (atTid t (fragRegs rb)).threads t = toThreadCpu (fragRegs rb) := by simp [atTid]
        change ((atTid t (fragRegs rb)).threads t • (wokenPreFrag ms woken ms.nextTid).threads t) • f_frame.threads t = _
        rw [ha0, hw0, tcf_unit_right]
      have htf_post : ((atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
          wokenPostFrag ms woken ms.nextTid) • f_frame).threads t =
          toThreadCpu (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) • f_frame.threads t := by
        have hw0 : (wokenPostFrag ms woken ms.nextTid).threads t = {} := by
          rw [wokenPostFrag_threads]; simp [htid_not_mem]
        have ha0 : (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })).threads t =
            toThreadCpu (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) := by simp [atTid]
        change ((atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })).threads t • (wokenPostFrag ms woken ms.nextTid).threads t) • f_frame.threads t = _
        rw [ha0, hw0, tcf_unit_right]
      have hpre_ne : ((atTid t (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).threads t ≠ {} := by
        rw [htf_pre]
        intro h0
        have hregs0 := congrArg ThreadCpuFrag.regs h0
        cases hr : (f_frame.threads t).regs with
        | none =>
          simp only [ThreadCpuFrag.op_regs, fragRegs, toThreadCpu, hr] at hregs0
          cases hregs0
        | some x =>
          simp only [ThreadCpuFrag.op_regs, fragRegs, toThreadCpu, hr] at hregs0
          cases hregs0
      obtain ⟨ts0, hts0, htr0⟩ := hT t hpre_ne
      rw [hts] at hts0; cases hts0
      rw [htf_pre] at htr0
      have hno_regs : (f_frame.threads t).regs = none := by
        have htr0_r : ExclOptRel (fun r => machineRegsOfThread ts = r)
            (some (Iris.Excl.excl (DiscreteVal.mk rb)) • (f_frame.threads t).regs) := by
          simpa [ThreadCpuFrag.op_regs, fragRegs, fragRegsCore, toThreadCpu] using htr0.1
        exact (exclOptRel_op_some_frame_none htr0_r).1
      refine ⟨parentTs, by rw [wakeThreads_threads_eq]; simp, ?_⟩
      rw [htf_post]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hreq : (toThreadCpu (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) • f_frame.threads t).regs =
            some (Iris.Excl.excl (DiscreteVal.mk { rb with x0 := BitVec.ofNat 64 woken.length })) := by
          change ORA.op (some (Iris.Excl.excl (DiscreteVal.mk { rb with x0 := BitVec.ofNat 64 woken.length })))
            (f_frame.threads t).regs = _
          rw [hno_regs]; rfl
        change ExclOptRel (fun v => machineRegsOfThread parentTs = v) _
        rw [hreq]; exact hp_rb
      · simpa [toThreadCpu, fragRegs, fragRegsCore, hp_tp] using htr0.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore, hp_ef] using htr0.2.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore, hp_sas] using htr0.2.2.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore, hp_sm] using htr0.2.2.2.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore, hp_sp] using htr0.2.2.2.2.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.1
      · simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2
    · by_cases hmem : isWokenLtid ms woken t = true
      · obtain ⟨o, wts, hlt_w, hwts, ho, hwrun, _⟩ := isWokenLtid_spec hc hwoken hmem
        have hne0 : t ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hwts; cases hwts
        have h1 : 1 ≤ t := Nat.pos_of_ne_zero hne0
        have hlt : t < ms.nextTid := by
          by_cases h : ms.nextTid ≤ t
          · rw [hwf.2.2.1 t h] at hwts; cases hwts
          · exact Nat.lt_of_not_le h
        have hcond : 1 ≤ t ∧ t < ms.nextTid ∧ isWokenLtid ms woken t = true := ⟨h1, hlt, hmem⟩
        have htf_pre : ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).threads t =
            toThreadCpu (fragRegs (machineRegsOfThread wts)) • f_frame.threads t := by
          have ha0 : (atTid tid (fragRegs rb)).threads t = {} := by simp [atTid, ht]
          have hw0 : (wokenPreFrag ms woken ms.nextTid).threads t = toThreadCpu (fragRegs (machineRegsOfThread wts)) := by
            rw [wokenPreFrag_threads]; simp [hcond, hwts]
          change ((atTid tid (fragRegs rb)).threads t • (wokenPreFrag ms woken ms.nextTid).threads t) • f_frame.threads t = _
          rw [ha0, hw0, tcf_unit_left]
        have htf_post : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
            wokenPostFrag ms woken ms.nextTid) • f_frame).threads t =
            toThreadCpu (fragRegs { machineRegsOfThread wts with x0 := 0#64 }) • f_frame.threads t := by
          have ha0 : (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })).threads t = {} := by simp [atTid, ht]
          have hw0 : (wokenPostFrag ms woken ms.nextTid).threads t = toThreadCpu (fragRegs { machineRegsOfThread wts with x0 := 0#64 }) := by
            rw [wokenPostFrag_threads]; simp [hcond, hwts]
          change ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })).threads t • (wokenPostFrag ms woken ms.nextTid).threads t) • f_frame.threads t = _
          rw [ha0, hw0, tcf_unit_left]
        have hpre_ne : ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).threads t ≠ {} := by
          rw [htf_pre]
          intro h0
          have hregs0 := congrArg ThreadCpuFrag.regs h0
          cases hr : (f_frame.threads t).regs with
          | none =>
            simp only [ThreadCpuFrag.op_regs, fragRegs, toThreadCpu, hr] at hregs0
            cases hregs0
          | some x =>
            simp only [ThreadCpuFrag.op_regs, fragRegs, toThreadCpu, hr] at hregs0
            cases hregs0
        obtain ⟨ts0, hts0, htr0⟩ := hT t hpre_ne
        rw [hwts] at hts0; cases hts0
        rw [htf_pre] at htr0
        have hno_regs : (f_frame.threads t).regs = none := by
          have htr0_r : ExclOptRel (fun r => machineRegsOfThread wts = r)
              (some (Iris.Excl.excl (DiscreteVal.mk (machineRegsOfThread wts))) • (f_frame.threads t).regs) := by
            simpa [ThreadCpuFrag.op_regs, fragRegs, fragRegsCore, toThreadCpu] using htr0.1
          exact (exclOptRel_op_some_frame_none htr0_r).1
        let wts' : ThreadState := {
          wts with
          regs := wts.regs.write 0#5 0#64
          pc := wts.pc + 4#64
          futexWait := none
          exclMon := none
          sve := wokenSves o
        }
        have hcond_w : (wts.status == .Running && decide (o ∈ woken)) = true := by
          simp [hwrun, ho]; rfl
        refine ⟨wts', by rw [wakeThreads_threads_eq]; simp [beq_false_of_ne ht, hlt_w, hcond_w, wts'], ?_⟩
        rw [htf_post]
        refine ⟨?_,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.1,
          by simpa [toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2⟩
        have hreq : (toThreadCpu (fragRegs { machineRegsOfThread wts with x0 := 0#64 }) • f_frame.threads t).regs =
            some (Iris.Excl.excl (DiscreteVal.mk { machineRegsOfThread wts with x0 := 0#64 })) := by
          change ORA.op (some (Iris.Excl.excl (DiscreteVal.mk { machineRegsOfThread wts with x0 := 0#64 })))
            (f_frame.threads t).regs = _
          rw [hno_regs]; rfl
        change ExclOptRel (fun v => machineRegsOfThread wts' = v) _
        rw [hreq]
        exact machineRegsOfThread_write_x0_wake wts (wokenSves o)
      · have htf_pre : ((atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid) • f_frame).threads t =
            f_frame.threads t := by
          have ha0 : (atTid tid (fragRegs rb)).threads t = {} := by simp [atTid, ht]
          have hw0 : (wokenPreFrag ms woken ms.nextTid).threads t = {} := by
            rw [wokenPreFrag_threads]; simp [hmem]
          change ((atTid tid (fragRegs rb)).threads t • (wokenPreFrag ms woken ms.nextTid).threads t) • f_frame.threads t = _
          rw [ha0, hw0, tcf_unit_left, tcf_unit_left]
        have htf_post : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
            wokenPostFrag ms woken ms.nextTid) • f_frame).threads t = f_frame.threads t := by
          have ha0 : (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })).threads t = {} := by simp [atTid, ht]
          have hw0 : (wokenPostFrag ms woken ms.nextTid).threads t = {} := by
            rw [wokenPostFrag_threads]; simp [hmem]
          change ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })).threads t • (wokenPostFrag ms woken ms.nextTid).threads t) • f_frame.threads t = _
          rw [ha0, hw0, tcf_unit_left, tcf_unit_left]
        rw [htf_post] at hne_f ⊢
        obtain ⟨ts0, hts0, htr0⟩ := hT t (by rw [htf_pre]; exact hne_f)
        rw [htf_pre] at htr0
        have hth_same : ms1.threads t = ms.threads t := by
          rw [wakeThreads_threads_eq]
          simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
          unfold isWokenLtid at hmem
          cases hl : ms.lthreads t with
          | none => simp [GhostMtState.threads, hl]
          | some p =>
            rcases p with ⟨o, wts⟩
            rw [hl] at hmem
            simp [GhostMtState.threads, hl, hmem]
        exact ⟨ts0, by rw [hth_same]; exact hts0, htr0⟩
  · -- `LinuxMemRel`
    rw [hlin_eq]
    exact (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms1.toLinuxOsState)
      rfl rfl rfl rfl rfl rfl hSh (hstk := rfl)).mp hL
  · -- `MtIcacheRel`
    rcases hIc with ⟨hc_ic, hrx⟩
    refine ⟨fun a ag ha => ?_, fun a r hr => ?_⟩
    · rw [hlin_eq] at ha; exact hc_ic a ag ha
    · rw [hrx_eq] at hr; exact hrx a r hr

/-- Shared post-step commit for multi-threaded `FUTEX_WAKE` (`private` or `shared`):
    extracts all `woken` waiters' `fragRegs` from `blockedRegsPool`, atomically updates
    `ownMtStateAuth` for the waker + all `woken` waiters, and delivers woken waiters' updated
    `fragRegs` into `wokenRegsPool`. -/
private theorem futex_wake_commit {onExit : ProcessOutcome → Prop} {ms : GhostMtState} {tid os : Tid}
    {ts : ThreadState} {pc uaddr : BitVec 64} {rb : MachineRegs}
    {sve' : SveState} {woken : List Tid} {wokenSves : Tid → SveState}
    (hwf : MtStateWf ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (_hpc : ts.pc = pc) (hawake : ts.futexWait = none)
    (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hrb : machineRegsOfThread ts = rb)
    (hsve_mp : sve'.pendingMovprfx = none)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
      (wokenSves wt).pendingMovprfx = none) :
    let parentTs : ThreadState :=
      { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
    let ms1 : GhostMtState := ms.wakeThreads tid parentTs woken wokenSves
    iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
      |==> iprop(MtStateInterp onExit ms1 ∗
                 ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
                 wokenRegsPool ms ms1 tid ms.nextTid ∗
                 (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                  else threadCont (mtWp onExit) ms1 ms.nextTid ⊤)) := by
  intro parentTs ms1
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hms1_nt : ms1.nextTid = ms.nextTid := rfl
  have hge1 : ms1.shared.groupExit = none := hge
  have hrb' : machineRegsOfThread parentTs = { rb with x0 := BitVec.ofNat 64 woken.length } := by
    rw [← hrb]; exact machineRegsOfThread_write_x0 ts (BitVec.ofNat 64 woken.length) (ts.pc + 4#64)
      none ts.clearChildTid ts.status ts.futexWait sve'
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
    rw [wakeThreads_threads_eq] at ht0
    by_cases ht : t = tid
    · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hsig.2 t ts hts
    · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at ht0
      cases hprev : ms.lthreads t with
      | none => simp only [hprev] at ht0; cases ht0
      | some p =>
        rcases p with ⟨o, wts⟩
        simp only [hprev] at ht0
        split at ht0
        · cases ht0; exact hsig.2 t wts (by simp [GhostMtState.threads, hprev])
        · cases ht0; exact hsig.2 t ts0 (by simp [GhostMtState.threads, hprev])
  have hwf1 : MtStateWf ms1 := by
    have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
    have hlt : tid < ms.nextTid := by
      by_cases h : tid < ms.nextTid
      · exact h
      · exfalso; rw [hwf.2.2.1 tid (Nat.le_of_not_lt h)] at hts; cases hts
    refine ⟨hwf.1, ?_, fun t ht => ?_, fun t ts0 ht0 hne_r => ?_,
      fun t ts0 hnem ht0 => ?_, fun _ => ?_, GhostMtState.coupled_wakeThreads hc hl hrun hrun,
      fun t ts0 ht0 => ?_,
      (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
      (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
    · rw [wakeThreads_threads_eq]
      have h0_none : ms.lthreads 0 = none := (GhostMtState.threads_eq_none_iff ms 0).mp hwf.2.1
      simp [beq_false_of_ne hne0.symm, h0_none]
    · rw [hms1_nt] at ht
      have hne_t : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
      have ht_none : ms.lthreads t = none := (GhostMtState.threads_eq_none_iff ms t).mp (hwf.2.2.1 t ht)
      rw [wakeThreads_threads_eq]
      simp [beq_false_of_ne hne_t, ht_none]
    · rw [wakeThreads_threads_eq] at ht0
      by_cases ht : t = tid
      · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hawake
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at ht0
        cases hprev : ms.lthreads t with
        | none => simp only [hprev] at ht0; cases ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [hprev] at ht0
          split at ht0
          · cases ht0; rfl
          · cases ht0; exact hwf.2.2.2.1 t ts0 (by simp [GhostMtState.threads, hprev]) hne_r
    · rw [wakeThreads_threads_eq] at ht0
      by_cases ht : t = tid
      · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hwf.2.2.2.2.1 t ts hnem hts
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at ht0
        cases hprev : ms.lthreads t with
        | none => simp only [hprev] at ht0; cases ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [hprev] at ht0
          split at ht0
          · cases ht0; exact hwf.2.2.2.2.1 t wts hnem (by simp [GhostMtState.threads, hprev])
          · cases ht0; exact hwf.2.2.2.2.1 t ts0 hnem (by simp [GhostMtState.threads, hprev])
    · obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.1 hge
      by_cases hm : mainTid = tid
      · subst hm; rw [hts] at hmts; cases hmts
        exact ⟨parentTs, by rw [wakeThreads_threads_eq]; simp, hrun⟩
      · unfold GhostMtState.threads at hmts
        cases hml : ms.lthreads mainTid with
        | none => rw [hml] at hmts; cases hmts
        | some p =>
          rcases p with ⟨o, wts⟩
          rw [hml] at hmts; simp only [Option.map_some, Option.some.injEq] at hmts; subst hmts
          rw [wakeThreads_threads_eq]
          simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte, hml]
          split
          · exact ⟨_, rfl, hmrun⟩
          · exact ⟨_, rfl, hmrun⟩
    · rw [wakeThreads_threads_eq] at ht0
      by_cases ht : t = tid
      · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact mtStateWf_sigTrampolineDepth hwf t ts hts
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at ht0
        cases hprev : ms.lthreads t with
        | none => simp only [hprev] at ht0; cases ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [hprev] at ht0
          split at ht0
          · cases ht0; exact mtStateWf_sigTrampolineDepth hwf t wts (by simp [GhostMtState.threads, hprev])
          · cases ht0; exact mtStateWf_sigTrampolineDepth hwf t ts0 (by simp [GhostMtState.threads, hprev])
  have hlive1 : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    rw [hge1]; exact ⟨tid, parentTs, by rw [wakeThreads_threads_eq]; simp, hrun⟩
  have hwoken_vl : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr ∧ (wokenSves wt).vlLen = wts.sve.vlLen := fun wt hwt => by
    obtain ⟨wts, h1, h2, h3, h4, _⟩ := hwoken wt hwt
    exact ⟨wts, h1, h2, h3, h4⟩
  have hsplit := blockedRegsPool_split_woken (parentTs := parentTs) hc hts hawake hawake hwoken_vl
    (k := ms.nextTid)
  have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
    (f := atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid)
    (f' := atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
           wokenPostFrag ms woken ms.nextTid)
    hva hsig1
    (fun f_frame _ _ hrel =>
      mtMachineRelProp_futex_wake hwf hts hawake hrb' rfl rfl rfl rfl rfl hwoken_vl f_frame hrel)
    (fun _ => mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
      (mtTpidrDiscardOnly_wokenPostFrag ms woken ms.nextTid))
    (fun _ => mtDitRel_of_noDit_swap
      (fun t => by
        change ((atTid tid _).threads t).dit • ((wokenPreFrag ms woken ms.nextTid).threads t).dit = none
        rw [atTid_dit_none, wokenPreFrag_threads]
        split
        · split <;> rfl
        · rfl)
      (fun t => by
        change ((atTid tid _).threads t).dit • ((wokenPostFrag ms woken ms.nextTid).threads t).dit = none
        rw [atTid_dit_none, wokenPostFrag_threads]
        split
        · split <;> rfl
        · rfl)
      fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨parentTs, by rw [wakeThreads_threads_eq]; simp, rfl⟩
        · unfold GhostMtState.threads at ht0
          cases hprev : ms.lthreads t with
          | none => rw [hprev] at ht0; cases ht0
          | some p =>
            rcases p with ⟨o, wts⟩
            rw [hprev] at ht0; simp only [Option.map_some, Option.some.injEq] at ht0; subst ht0
            rw [wakeThreads_threads_eq]
            simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, hprev]
            split <;> exact ⟨_, rfl, rfl⟩)
    (fun _ t => by
      change ExclMonUnknownOnly (((atTid tid _).threads t).exclMon • ((wokenPostFrag ms woken ms.nextTid).threads t).exclMon)
      rw [wokenPostFrag_threads]
      by_cases ht : t = tid
      · subst ht
        have hnot_mem : isWokenLtid ms woken t = false := Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨_, wts, _, hwts, _, _, hfw⟩ := isWokenLtid_spec hc hwoken_vl hmem
          rw [hts] at hwts; cases hwts; rw [hawake] at hfw; cases hfw
        simp only [atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu, fragRegs, fragRegsCore, hnot_mem,
          Bool.false_eq_true, _root_.and_false]
        change ExclMonUnknownOnly (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none)
        trivial
      · simp only [atTid, beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
        split
        · cases ms.threads t with
          | none => change ExclMonUnknownOnly (ORA.op none none); trivial
          | some _ => change ExclMonUnknownOnly (ORA.op none (some (Iris.Excl.excl ⟨none⟩))); trivial
        · change ExclMonUnknownOnly (ORA.op none none); trivial)
    (hfpcr' := fun hfpcr t ts0 ht0 => by
      rw [wakeThreads_threads_eq] at ht0
      by_cases ht : t = tid
      · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hfpcr t ts hts
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at ht0
        cases hprev : ms.lthreads t with
        | none => simp only [hprev] at ht0; cases ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [hprev] at ht0
          split at ht0
          · cases ht0; exact hfpcr t wts (by simp [GhostMtState.threads, hprev])
          · cases ht0; exact hfpcr t ts0 (by simp [GhostMtState.threads, hprev]))
    (hmov' := fun hmov t ts0 ht0 => by
      rw [wakeThreads_threads_eq] at ht0
      by_cases ht : t = tid
      · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hsve_mp
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at ht0
        cases hprev : ms.lthreads t with
        | none => simp only [hprev] at ht0; cases ht0
        | some p =>
          rcases p with ⟨o, wts⟩
          simp only [hprev] at ht0
          split at ht0
          · rename_i hcond_w
            cases ht0
            have ho_mem : o ∈ woken := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond_w).2
            obtain ⟨_, _, _, _, _, hmp_w⟩ := hwoken o ho_mem
            exact hmp_w
          · cases ht0; exact hmov t ts0 (by simp [GhostMtState.threads, hprev]))
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms1)
        (f := atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid)
        (f' := atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }) •
               wokenPostFrag ms woken ms.nextTid)
        (fun t => by
          simp only [MtMachineFrag.op_threads, wokenPreFrag_threads, wokenPostFrag_threads]
          by_cases hteq : t = tid
          · subst hteq
            have hnot_mem : isWokenLtid ms woken t = false := Bool.eq_false_iff.mpr fun hmem => by
              obtain ⟨_, wts, _, hwts, _, _, hfw⟩ := isWokenLtid_spec hc hwoken_vl hmem
              rw [hts] at hwts; cases hwts; rw [hawake] at hfw; cases hfw
            simp only [atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu, fragRegs, fragRegsCore, hnot_mem,
              Bool.false_eq_true, _root_.and_false]
            rfl
          · simp only [atTid, beq_false_of_ne hteq, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : 1 ≤ t ∧ t < ms.nextTid ∧ isWokenLtid ms woken t = true
            · simp only [hcond]
              cases ms.threads t <;> rfl
            · simp only [hcond]; rfl)
        (fun t => by
          simp only [MtMachineFrag.op_threads, wokenPreFrag_threads, wokenPostFrag_threads]
          by_cases hteq : t = tid
          · subst hteq
            have hnot_mem : isWokenLtid ms woken t = false := Bool.eq_false_iff.mpr fun hmem => by
              obtain ⟨_, wts, _, hwts, _, _, hfw⟩ := isWokenLtid_spec hc hwoken_vl hmem
              rw [hts] at hwts; cases hwts; rw [hawake] at hfw; cases hfw
            simp only [atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu, fragRegs, fragRegsCore, hnot_mem,
              Bool.false_eq_true, _root_.and_false]
            rfl
          · simp only [atTid, beq_false_of_ne hteq, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : 1 ≤ t ∧ t < ms.nextTid ∧ isWokenLtid ms woken t = true
            · simp only [hcond]
              cases ms.threads t <;> rfl
            · simp only [hcond]; rfl)
        (by simp [MtMachineFrag.op_zvaGranule, atTid, fragRegs, fragRegsCore,
              wokenPreFrag_zvaGranule, wokenPostFrag_zvaGranule])
        (by simp [MtMachineFrag.op_cacheLine, atTid, fragRegs, fragRegsCore,
              wokenPreFrag_cacheLine, wokenPostFrag_cacheLine])
        rfl rfl
        (exclMonPreservedOrCleared_wakeThreads (ms := ms) (tid := tid) (parentTs := parentTs)
          (woken := woken) (wokenSves := wokenSves) rfl)
        hhw
        (hcpuf := by simp [MtMachineFrag.op_cpuBits, atTid, fragRegs, fragRegsCore,
          wokenPreFrag_cpuBits, wokenPostFrag_cpuBits]))
  have hprep :
      iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
        iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb) • wokenPreFrag ms woken ms.nextTid)) ∗
              blockedRegsPool ms1 ms.nextTid) := by
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hsplit)).trans ?_
    rw [ownMtFrag_op]
    calc iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
               (ownMtStateAuth ms ∗ (blockedRegsPool ms1 ms.nextTid ∗ ownMtFrag (wokenPreFrag ms woken ms.nextTid))))
        ⊢ iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
                ((ownMtStateAuth ms ∗ ownMtFrag (wokenPreFrag ms woken ms.nextTid)) ∗
                 blockedRegsPool ms1 ms.nextTid)) :=
          Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
      _ ⊢ iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗
                 (ownMtStateAuth ms ∗ ownMtFrag (wokenPreFrag ms woken ms.nextTid))) ∗
                blockedRegsPool ms1 ms.nextTid) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop((ownMtStateAuth ms ∗
                 (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (wokenPreFrag ms woken ms.nextTid))) ∗
                blockedRegsPool ms1 ms.nextTid) :=
          Iris.BI.sep_mono (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)) .rfl
  refine (hprep.trans (Iris.BI.sep_mono hupd .rfl)).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
  rw [ownMtFrag_op]
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by simp [hms1_nt]
  rw [hite]
  have hsi1 : iprop(ownMtStateAuth ms1 ∗ blockedRegsPool ms1 ms.nextTid) ⊢ MtStateInterp onExit ms1 := by
    have h0 := mtStateInterp_intro (onExit := onExit) hwf1 hlive1
    simpa only [hge1, Option.isNone_none, ↓reduceIte, hms1_nt] using h0
  have hwpost := ownMtFrag_wokenPostFrag_to_wokenRegsPool (parentTs := parentTs) hc hts hawake hwoken_vl
    (k := ms.nextTid)
  calc iprop((ownMtStateAuth ms1 ∗
              (ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
               ownMtFrag (wokenPostFrag ms woken ms.nextTid))) ∗
             blockedRegsPool ms1 ms.nextTid)
      ⊢ iprop(ownMtStateAuth ms1 ∗
              ((ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
                ownMtFrag (wokenPostFrag ms woken ms.nextTid)) ∗
               blockedRegsPool ms1 ms.nextTid)) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(ownMtStateAuth ms1 ∗
              (blockedRegsPool ms1 ms.nextTid ∗
               (ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
                ownMtFrag (wokenPostFrag ms woken ms.nextTid)))) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
    _ ⊢ iprop((ownMtStateAuth ms1 ∗ blockedRegsPool ms1 ms.nextTid) ∗
              (ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
               ownMtFrag (wokenPostFrag ms woken ms.nextTid))) := Iris.BI.sep_assoc.mpr
    _ ⊢ iprop(MtStateInterp onExit ms1 ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
              wokenRegsPool ms ms1 tid ms.nextTid ∗ emp) :=
        Iris.BI.sep_mono hsi1 (Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwpost .rfl)))

/-- `SYS_futex` (`98`, `FUTEX_WAKE_PRIVATE`) on any thread `tid` at arbitrary mask `E`:
    wakes `woke ≤ maxWake` blocked waiters (where `maxWake = if (rb.x2.truncate 32).toInt ≤ 0
    then 0 else (rb.x2.truncate 32).toNat`), hands every woken waiter its updated register state
    (`X0 := 0`, `PC += 4`), returns `woke` in `X0`, and advances `PC` by 4 without requiring
    memory ownership of `uaddr`. -/
theorem wpOneStep_futex_wake_private {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hcmd : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAKE)
    (hpriv : (rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) ≠ 0#32)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ∃ woke : Nat,
                ⌜woke ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
                ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woke })))) := by
  rw [wpOneStep_eq_mt]
  refine wpOneStepMt_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
             ownMtFrag (atTid tid (fragRegs rb))) ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb⌝ := by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans ?_
    rw [← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrel_r := mtMachineRelProp_mono_right hrel
    have hrb_single := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel_r).2.1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
      have h1 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
        simpa [projectTid_atTid] using hrb_single
      exact h1.1
    exact ⟨hva, hsig, hmov, hfetch, hrb⟩
  refine (assert_pure_mt hagree).trans (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  let maxWake : Nat := if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ (sve' : SveState) (woken : List Tid) (wokenSves : Tid → SveState),
        sve'.vlLen = ts.sve.vlLen ∧
        sve'.pendingMovprfx = none ∧
        woken.Nodup ∧
        woken.length ≤ maxWake ∧
        (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
          wts.futexWait = some rb.x0 ∧ wts.futexPrivate = true ∧
          (wts.futexBitset &&& FUTEX_BITSET_MATCH_ANY) ≠ 0#32 ∧
          (wokenSves wt).vlLen = wts.sve.vlLen ∧
          (wokenSves wt).pendingMovprfx = none) ∧
        ms'_raw = { ms.ms with threads := (fun t =>
          if t == os then some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else if t ∈ woken then
            (ms.ms.threads t).map fun wts =>
              { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
          else ms.ms.threads t) } := fun ms'_raw => by
    unfold MtSvcStep MtFutexStep
    have h1 : (SYS_FUTEX == SYS_CLONE) = false := by decide
    have h2 : (SYS_FUTEX == SYS_EXIT) = false := by decide
    have h3 : (SYS_FUTEX == SYS_EXIT_GROUP) = false := by decide
    have h4 : (SYS_FUTEX == SYS_GETTID) = false := by decide
    have h5 : (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false := by decide
    have hnw : (FUTEX_WAKE == FUTEX_WAIT) = false := by decide
    have hnb : ((FUTEX_WAKE &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by decide
    have hnwb : (FUTEX_WAKE == FUTEX_WAKE_BITSET) = false := by decide
    have hpr : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true := bne_iff_ne.mpr hpriv
    simp only [Program.pureMem, Program.pureWithSvc, hx8, hx0, hx1, hx2, h1, h2, h3, h4, h5, hcmd, hnw, hnb, hnwb, hpr,
      haddr_align, haddr_va, Bool.false_eq_true, beq_self_eq_true, futexKeyCheck,
      bne_self_eq_false, decide_true, Bool.not_true, Bool.true_or, Bool.false_or, Bool.false_and, ↓reduceIte, maxWake]
    constructor
    · rintro ⟨sve', hsve, hmp, woken, wokenSves, hnd, hle, hw, hms'⟩
      exact ⟨sve', woken, wokenSves, hsve, hmp, hnd, hle, hw, hms'⟩
    · rintro ⟨sve', woken, wokenSves, hsve, hmp, hnd, hle, hw, hms'⟩
      exact ⟨sve', hsve, hmp, woken, wokenSves, hnd, hle, hw, hms'⟩
  have hstep1 : MtStep Program.pureMem ms.ms os
      (ms.ms.setThread os { ts with regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64, exclMon := none, sve := ts.sve }) :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp
      ((hsvc_iff _).mpr ⟨ts.sve, [], (fun _ => ts.sve), rfl, hnomp, List.nodup_nil, Nat.zero_le _,
        fun _ h => False.elim (List.not_mem_nil h), by simp [MtState.setThread]⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ (sve' : SveState) (woken : List Tid) (wokenSves : Tid → SveState),
      sve'.pendingMovprfx = none ∧
      woken.length ≤ maxWake ∧
      (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
        wts.futexWait = some rb.x0 ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
        (wokenSves wt).pendingMovprfx = none) ∧
      ms'_raw = { ms.ms with threads := (fun t =>
        if t == os then some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        else if t ∈ woken then
          (ms.ms.threads t).map fun wts =>
            { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
        else ms.ms.threads t) } := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      rcases (hsvc_iff ms'_raw).mp hsvc with ⟨sve', woken, wokenSves, _, hmp, _, hle, hw, hms'⟩
      exact ⟨sve', woken, wokenSves, hmp, hle, fun wt hm => let ⟨wts, h1, h2, h3, _, _, h4, h5⟩ := hw wt hm; ⟨wts, h1, h2, h3, h4, h5⟩, hms'⟩
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', woken, wokenSves, hsve_mp, hle, hw, hms'_raw⟩
  let parentTs : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let ms1 : GhostMtState := ms.wakeThreads tid parentTs woken wokenSves
  have hms1_raw : ms1.ms = ms'_raw := by
    rw [hms'_raw]; simp [ms1, parentTs, GhostMtState.wakeThreads, hos_eq]
  have hrel_g : GhostMtStepRel ms ms1 tid :=
    ghostMtStepRel_wakeThreads hc fun wt hwt => by
      obtain ⟨wts, hwts, hwrun, hwfw, _, _⟩ := hw wt hwt
      exact ⟨wts, hwts, hwrun, by simp [hwfw]⟩
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have htn : threadNext ms1 tid = .runnable (pc + 4#64) := by
    rw [threadNext_eq, wakeThreads_threads_eq]
    simp only [ms1, parentTs, GhostMtState.shared, GhostMtState.wakeThreads, hge, Option.isSome_none,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hrun, hawake, hpc]
    rfl
  refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
  refine (futex_wake_commit (onExit := onExit) (sve' := sve') hwf hge hl hrun hpc hawake hva hsig hrb hsve_mp hw).trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms1_raw, hrel_g, Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_wakeThreads rfl⟩)⟩ ?_)
  rw [htn]
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)
  exact mt_sep_pure_intro_l rfl (Iris.BI.exists_intro_trans woken.length (mt_sep_pure_intro_l hle .rfl))

/-- `SYS_futex` (`98`, `FUTEX_WAKE_PRIVATE`) returning `woke ≤ max 1 (rb.x2.truncate 32).toNat` in `X0`. -/
theorem wpOneStep_futex_wake {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hcmd : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAKE)
    (hpriv : (rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) ≠ 0#32)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ∃ woke : Nat, ⌜woke ≤ max 1 (rb.x2.truncate 32).toNat⌝ ∗
                ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woke })))) :=
  (wpOneStep_futex_wake_private halign hnr hcmd hpriv haddr_align haddr_va).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_mono .rfl
      (Iris.BI.exists_elim fun woke => mt_sep_pure_elim_l fun hle =>
        Iris.BI.exists_intro_trans woke (mt_sep_pure_intro_l
          (Nat.le_trans hle (by split; { exact Nat.le_max_left _ _ }; exact Nat.le_max_right _ _)) .rfl)))

/-- `SYS_futex` (`98`, shared or private `FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`) on any writable
    4-byte aligned futex word `fragPtsTo rb.x0 (.own 1) oldBs` (`oldBs.length = 4`), waking
    arbitrary blocked waiters (`woke ≤ max 1 (rb.x2.truncate 32).toNat`). -/
theorem wpOneStep_futex_wake_shared {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hcmd : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAKE)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (hlen : oldBs.length = 4) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)) ∗
              ∃ woke : Nat, ⌜woke ≤ max 1 (rb.x2.truncate 32).toNat⌝ ∗
                ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woke })))) := by
  rw [wpOneStep_eq_mt]
  refine wpOneStepMt_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs))) ∗
            ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb ∧
         ms.shared.mem.canWrite rb.x0 4 = true ∧
         rb.x0.toNat + 4 ≤ USER_VA_LIMIT⌝ := by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans ?_
    rw [← ownMtFrag_op, ← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrest1 := mtMachineRelProp_mono_right hrel
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
    simp only [projectTid_op, projectTid_atTid] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hlen64 : oldBs.length ≤ 2 ^ 64 := by rw [hlen]; decide
    obtain ⟨_, hcw0, _⟩ := ptsTo_full_cells_of_rel hlen64 (ORA.comm (x := fragPtsTo rb.x0 (.own 1) oldBs) ▸ hs1)
    have hcw : ms.shared.mem.canWrite rb.x0 4 = true := by rwa [← hlen]
    have hva_u : rb.x0.toNat + 4 ≤ USER_VA_LIMIT :=
      va_bound_of_canWrite hva (by decide) (by decide) hcw
    exact ⟨hva, hsig, hmov, hfetch, hrb, hcw, hva_u⟩
  refine (assert_pure_mt hagree).trans
    (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb, hcw, hva_u⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  let maxWake : Nat := if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ (sve' : SveState) (woken : List Tid) (wokenSves : Tid → SveState),
        sve'.vlLen = ts.sve.vlLen ∧
        sve'.pendingMovprfx = none ∧
        woken.Nodup ∧
        woken.length ≤ maxWake ∧
        (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
          wts.futexWait = some rb.x0 ∧
          wts.futexPrivate = ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) ∧
          (wts.futexBitset &&& FUTEX_BITSET_MATCH_ANY) ≠ 0#32 ∧
          (wokenSves wt).vlLen = wts.sve.vlLen ∧
          (wokenSves wt).pendingMovprfx = none) ∧
        ms'_raw = { ms.ms with threads := (fun t =>
          if t == os then some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else if t ∈ woken then
            (ms.ms.threads t).map fun wts =>
              { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
          else ms.ms.threads t) } := fun ms'_raw => by
    unfold MtSvcStep MtFutexStep
    have h1 : (SYS_FUTEX == SYS_CLONE) = false := by decide
    have h2 : (SYS_FUTEX == SYS_EXIT) = false := by decide
    have h3 : (SYS_FUTEX == SYS_EXIT_GROUP) = false := by decide
    have h4 : (SYS_FUTEX == SYS_GETTID) = false := by decide
    have h5 : (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false := by decide
    have hnw : (FUTEX_WAKE == FUTEX_WAIT) = false := by decide
    have hnb : ((FUTEX_WAKE &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by decide
    have hnwb : (FUTEX_WAKE == FUTEX_WAKE_BITSET) = false := by decide
    simp only [Program.pureMem, Program.pureWithSvc, hx8, hx0, hx1, hx2, h1, h2, h3, h4, h5, hcmd, hnw, hnb, hnwb,
      haddr_align, hva_u, hcw, Bool.false_eq_true, beq_self_eq_true, futexKeyCheck,
      bne_self_eq_false, decide_true, Bool.not_true, Bool.or_true, Bool.false_or, Bool.false_and, ↓reduceIte, maxWake]
    constructor
    · rintro ⟨sve', hsve, hmp, woken, wokenSves, hnd, hle, hw, hms'⟩
      exact ⟨sve', woken, wokenSves, hsve, hmp, hnd, hle, hw, hms'⟩
    · rintro ⟨sve', woken, wokenSves, hsve, hmp, hnd, hle, hw, hms'⟩
      exact ⟨sve', hsve, hmp, woken, wokenSves, hnd, hle, hw, hms'⟩
  have hstep1 : MtStep Program.pureMem ms.ms os
      (ms.ms.setThread os { ts with regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64, exclMon := none, sve := ts.sve }) :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp
      ((hsvc_iff _).mpr ⟨ts.sve, [], (fun _ => ts.sve), rfl, hnomp, List.nodup_nil, Nat.zero_le _,
        fun _ h => False.elim (List.not_mem_nil h), by simp [MtState.setThread]⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ (sve' : SveState) (woken : List Tid) (wokenSves : Tid → SveState),
      sve'.pendingMovprfx = none ∧
      woken.length ≤ maxWake ∧
      (∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
        wts.futexWait = some rb.x0 ∧ (wokenSves wt).vlLen = wts.sve.vlLen ∧
        (wokenSves wt).pendingMovprfx = none) ∧
      ms'_raw = { ms.ms with threads := (fun t =>
        if t == os then some { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        else if t ∈ woken then
          (ms.ms.threads t).map fun wts =>
            { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
        else ms.ms.threads t) } := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      rcases (hsvc_iff ms'_raw).mp hsvc with ⟨sve', woken, wokenSves, _, hmp, _, hle, hw, hms'⟩
      exact ⟨sve', woken, wokenSves, hmp, hle, fun wt hm => let ⟨wts, h1, h2, h3, _, _, h4, h5⟩ := hw wt hm; ⟨wts, h1, h2, h3, h4, h5⟩, hms'⟩
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', woken, wokenSves, hsve_mp, hle, hw, hms'_raw⟩
  let parentTs : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
  let ms1 : GhostMtState := ms.wakeThreads tid parentTs woken wokenSves
  have hms1_raw : ms1.ms = ms'_raw := by
    rw [hms'_raw]; simp [ms1, parentTs, GhostMtState.wakeThreads, hos_eq]
  have hrel_g : GhostMtStepRel ms ms1 tid :=
    ghostMtStepRel_wakeThreads hc fun wt hwt => by
      obtain ⟨wts, hwts, hwrun, hwfw, _, _⟩ := hw wt hwt
      exact ⟨wts, hwts, hwrun, by simp [hwfw]⟩
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have htn : threadNext ms1 tid = .runnable (pc + 4#64) := by
    rw [threadNext_eq, wakeThreads_threads_eq]
    simp only [ms1, parentTs, GhostMtState.shared, GhostMtState.wakeThreads, hge, Option.isSome_none,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hrun, hawake, hpc]
    rfl
  have hre :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs))) ∗
            ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
        iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs))) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
    calc iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs))) ∗
               (ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid))
        ⊢ iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
                (ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)) ∗
                 (ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid))) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
                ((ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ∗
                 ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)))) :=
          Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
      _ ⊢ iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ∗
                ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs))) := Iris.BI.sep_assoc.mpr
  refine (hre.trans (Iris.BI.sep_mono (futex_wake_commit (onExit := onExit) (sve' := sve') hwf hge hl hrun hpc hawake hva hsig hrb hsve_mp hw) .rfl)).trans ?_
  refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms1_raw, hrel_g, Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_wakeThreads rfl⟩)⟩ ?_)
  rw [htn]
  have hle_nat : woken.length ≤ max 1 (rb.x2.truncate 32).toNat :=
    Nat.le_trans hle (by dsimp only [maxWake]; split <;> omega)
  calc iprop((MtStateInterp onExit ms1 ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
              wokenRegsPool ms ms1 tid ms.nextTid ∗
              (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
               else threadCont (mtWp onExit) ms1 ms.nextTid ⊤)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)))
      ⊢ iprop(MtStateInterp onExit ms1 ∗
              ((ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length })) ∗
                (wokenRegsPool ms ms1 tid ms.nextTid ∗
                 (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                  else threadCont (mtWp onExit) ms1 ms.nextTid ⊤))) ∗
               ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(MtStateInterp onExit ms1 ∗
              ((ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)) ∗
                ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woken.length }))) ∗
               (wokenRegsPool ms ms1 tid ms.nextTid ∗
                (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
                 else threadCont (mtWp onExit) ms1 ms.nextTid ⊤)))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mpr)
    _ ⊢ iprop(MtStateInterp onExit ms1 ∗
              (⌜some (pc + 4#64) = some (pc + 4#64)⌝ ∗
               ownMtFrag (atTid tid (fragPtsTo rb.x0 (.own 1) oldBs)) ∗
               ∃ woke : Nat, ⌜woke ≤ max 1 (rb.x2.truncate 32).toNat⌝ ∗
                 ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 woke }))) ∗
              wokenRegsPool ms ms1 tid ms.nextTid ∗
              (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
               else threadCont (mtWp onExit) ms1 ms.nextTid ⊤)) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
          (mt_sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.exists_intro_trans woken.length (mt_sep_pure_intro_l hle_nat .rfl)))) .rfl)

private theorem mem_read32_of_bytes (m : Memory) (addr : BitVec 64) (v : BitVec 32)
    (h : ∀ (i : Nat) (hi : i < 4), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 v)[i]'(by simpa [leBytes32] using hi)) :
    m.read32 addr = v := by
  have h0 : m.read8 (addr + 0#64) = v.extractLsb' 0 8 := by simpa [leBytes32] using h 0 (by decide)
  have h1 : m.read8 (addr + 1#64) = v.extractLsb' 8 8 := by simpa [leBytes32] using h 1 (by decide)
  have h2 : m.read8 (addr + 2#64) = v.extractLsb' 16 8 := by simpa [leBytes32] using h 2 (by decide)
  have h3 : m.read8 (addr + 3#64) = v.extractLsb' 24 8 := by simpa [leBytes32] using h 3 (by decide)
  simp only [Mem.read32, h0, h1, h2, h3]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, BitVec.getLsbD_eq_getElem, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp only [h8, ↓reduceDIte, show i - 8 < 8 by omega, BitVec.getLsbD_eq_getElem, show 8 + (i - 8) < 32 by omega]
      congr 1; omega
    · by_cases h24 : i < 24
      · simp only [h8, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          BitVec.getLsbD_eq_getElem, show 16 + (i - 8 - 8) < 32 by omega]
        congr 1; omega
      · simp only [h8, ↓reduceDIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          BitVec.getLsbD_eq_getElem, show 24 + (i - 8 - 8 - 8) < 32 by omega]
        congr 1; omega

/-- Blocking `SYS_futex` (`98`, `FUTEX_WAIT` / `FUTEX_WAIT_PRIVATE`, `timeout = 0`) on any thread
    `tid` at arbitrary mask `E`, reading `*uaddr` from ANY fractional ownership `fragPtsTo rb.x0 dq
    (leBytes32 curVal)`:
    - If `curVal ≠ rb.x2.truncate 32`: does not block, returns `.runnable (pc + 4#64)` with
      `X0 := -EAGAIN`, and returns `fragPtsTo rb.x0 dq (leBytes32 curVal)`.
    - If `curVal = rb.x2.truncate 32`: transitions thread `tid` to `.blocked pc rb` (depositing
      `fragRegs rb` into `blockedRegsPool`), immediately returning `fragPtsTo rb.x0 dq (leBytes32
      curVal)` at mask `E` so the caller closes any opened invariant before blocking and resumes at
      `pc + 4#64` with `X0 := 0#64` upon `FUTEX_WAKE` or spurious wake. -/
private theorem canWrite_of_fragPtsTo_ne_discard {s : Arm64.State} {addr : BitVec 64}
    {dq : Iris.DFrac} {bs : List (BitVec 8)} {bf : MachineFrag}
    (hne : dq ≠ .discard)
    (hrel : MachineRelProp s (fragPtsTo addr dq bs • bf)) :
    s.mem.canWrite addr bs.length = true := by
  have hpts : MachineRelProp s (fragPtsTo addr dq bs) :=
    machineRelPropCore_mono arm64LinuxCpuView hrel ⟨bf, rfl⟩
  obtain ⟨hlen, _⟩ := machineRelPropCore_fragPtsTo_read8 arm64LinuxCpuView hpts
  have hcell : ∀ (i : Nat), i < bs.length →
      s.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw := by
    intro i hi
    have hi_lt : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi hlen
    let a := addr + BitVec.ofNat 64 i
    have hsub : (a - addr).toNat = i := by
      have ha : a - addr = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm addr, BitVec.add_sub_cancel]
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
    have hidx : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
    have hfrag : (fragPtsTo addr dq bs).dataMem a =
        some (.inr (dq, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, _, _, _, _, hperm⟩ := hpts.2.2.1 a _ hfrag
    cases dq with
    | discard => exact absurd rfl hne
    | own _ | ownDiscard _ => exact hperm
  have hall : ∀ (k : Nat) (off : Nat), off + k ≤ bs.length →
      s.mem.allPerm (fun p => p.w && !p.x) (addr + BitVec.ofNat 64 off) k = true := by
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
  simpa [Mem.canWrite] using hall bs.length 0 (by omega)

theorem wpOneStepMt_futex_wait {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {curVal : BitVec 32}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hcmd : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
    (htimeout : rb.x3 = 0#64)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT)
    (hprivOrRw : ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) = true ∨ dq ≠ .discard := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ⊢
      wpOneStepMt onExit tid E pc (fun tn =>
        if curVal != rb.x2.truncate 32 then
          iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                ownMtFrag (atTid tid (fragRegs { rb with x0 := -Arm64.EAGAIN })) ∗
                ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))
        else
          iprop(⌜tn = .blocked pc rb⌝ ∗
                ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))) := by
  refine wpOneStepMt_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ∗
            ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb ∧
         ms.shared.mem.canRead rb.x0 4 = true ∧
         ms.shared.mem.read32 rb.x0 = curVal ∧
         (dq ≠ .discard → ms.shared.mem.canWrite rb.x0 4 = true)⌝ := by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans ?_
    rw [← ownMtFrag_op, ← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrest1 := mtMachineRelProp_mono_right hrel
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
    simp only [projectTid_op, projectTid_atTid] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hpts_rel := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView
      (ORA.comm (x := fragPtsTo rb.x0 dq (leBytes32 curVal)) ▸ hs1)
    have hcr : ms.shared.mem.canRead rb.x0 4 = true := by
      simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle, leBytes32] using hpts_rel.2.1
    have hrd : ms.shared.mem.read32 rb.x0 = curVal :=
      mem_read32_of_bytes ms.shared.mem rb.x0 curVal (fun i hi => by
        simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hpts_rel.2.2.2 i (by simpa [leBytes32] using hi))
    have hcw_fn : dq ≠ .discard → ms.shared.mem.canWrite rb.x0 4 = true := fun hne => by
      have hcw0 := canWrite_of_fragPtsTo_ne_discard hne
        (ORA.comm (x := fragPtsTo rb.x0 dq (leBytes32 curVal)) ▸ hs1)
      simpa [GhostMtState.toThreadSingle, MtState.toThreadSingle, leBytes32] using hcw0
    exact ⟨hva, hsig, hmov, hfetch, hrb, hcr, hrd, hcw_fn⟩
  refine (assert_pure_mt hagree).trans
    (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb, hcr, hrd, hcw_fn⟩ => ?_)
  have hkey : futexKeyCheck USER_VA_LIMIT ms.shared.mem rb.x0
      ((rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32) false = .ok () := by
    rcases hprivOrRw with hp | hne
    · simp [futexKeyCheck, haddr_align, haddr_va, hp]
    · simp [futexKeyCheck, haddr_align, haddr_va, hcw_fn hne]
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hallr : ms.shared.mem.allPerm (·.r) rb.x0 4 = true := by
    unfold Mem.canRead at hcr
    exact (Bool.and_eq_true _ _ |>.mp hcr).1
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_FUTEX := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = rb.x2 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = 0#64 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact htimeout
  by_cases hne_val : (curVal != rb.x2.truncate 32) = true
  · -- Non-blocking `-EAGAIN` branch (`*uaddr ≠ val`)
    let mkTs (sve' : SveState) : ThreadState :=
      { ts with regs := ts.regs.write 0#5 (-Arm64.EAGAIN), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
    let mkMs (sve' : SveState) : GhostMtState := ms.setThread tid (mkTs sve')
    have hms_raw : ∀ sve', (mkMs sve').ms = ms.ms.setThread os (mkTs sve') := fun sve' => by
      simp [mkMs, GhostMtState.setThread, hos_eq]
    have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
        ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
          ms'_raw = ms.ms.setThread os (mkTs sve') := fun ms'_raw => by
      unfold MtSvcStep MtFutexStep
      have h1 : (SYS_FUTEX == SYS_CLONE) = false := by decide
      have h2 : (SYS_FUTEX == SYS_EXIT) = false := by decide
      have h3 : (SYS_FUTEX == SYS_EXIT_GROUP) = false := by decide
      have h4 : (SYS_FUTEX == SYS_GETTID) = false := by decide
      have h5 : (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false := by decide
      have hnb : ((FUTEX_WAIT &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by decide
      simp only [Program.pureMem, Program.pureWithSvc, hx8, hx0, hx1, hx2, hx3, h1, h2, h3, h4, h5, hcmd, hnb,
        hkey, hallr, hcr, hrd, hne_val,
        Bool.false_eq_true, beq_self_eq_true, bne_self_eq_false, Bool.not_true,
        Bool.true_or, Bool.false_and, ↓reduceIte, mkTs]
    have hstep1 : MtStep Program.pureMem ms.ms os (ms.ms.setThread os (mkTs ts.sve)) :=
      MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
    refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
    refine Iris.BI.forall_intro fun ms'_raw => ?_
    apply Iris.BI.wand_intro
    refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
    have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os (mkTs sve') := by
      cases hmt with
      | exec _ hts' _ _ hfet hnsvc =>
        rw [hts_raw] at hts'; cases hts'
        rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
      | exec_svc _ hts' _ _ _ _ hsvc =>
        rw [hts_raw] at hts'; cases hts'; exact (hsvc_iff ms'_raw).mp hsvc
      | exec_svc_movprfx _ hts' _ _ _ hmp =>
        rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
      | halt_unmapped _ hts' _ _ _ hfet =>
        rw [hts_raw] at hts'; cases hts'
        rw [hfetch] at hfet; cases hfet
      | futex_spurious_wake _ hts' _ hw =>
        rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
      | futex_deadlock_stutter _ hts' _ hw _ =>
        rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
      | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
        rw [hts_raw] at hts'; cases hts'
        rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
      | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
        rw [hts_raw] at hts'; cases hts'
        have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
      | futex_signal_wake _ _ hts' _ hw _ _ =>
        rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    rcases hex with ⟨sve', _, hsve_mp, rfl⟩
    let ts' := mkTs sve'
    let ms1 := mkMs sve'
    refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
    have hrb' : machineRegsOfThread ts' = { rb with x0 := -Arm64.EAGAIN } := by
      rw [← hrb]; exact machineRegsOfThread_write_x0 ts (-Arm64.EAGAIN) (ts.pc + 4#64) none
        ts.clearChildTid ts.status ts.futexWait sve'
    have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
      (f := atTid tid (fragRegs rb))
      (f' := atTid tid (fragRegs { rb with x0 := -Arm64.EAGAIN }))
      hva (mtSigStateInv_setThread hsig hts rfl rfl)
      (fun f_frame _ _ hrel =>
        mtMachineRelProp_setThread_regs hts hrb' rfl rfl rfl rfl rfl f_frame hrel)
      (hdit := fun _ => mtDitRel_of_noDit_swap (atTid_dit_none tid _) (atTid_dit_none tid _)
        fun t ts0 ht0 => by
          by_cases h : t = tid
          · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], rfl⟩
          · exact ⟨ts0, by simp [ms1, mkMs, GhostMtState.threads_setThread, h, ht0], rfl⟩)
      (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
      (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
      (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_swap (ms := ms) (ms' := ms1) rfl rfl
      (exclMonPreserved_setThread_none (ms := ms) (tid := tid) (ts' := ts') rfl) ff hhw)
    have hre :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
               ownMtFrag (atTid tid (fragRegs rb)) ∗
               ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ∗
              ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
          iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗
                (blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
      calc iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ∗
                 (ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid))
          ⊢ iprop((ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ∗
                  (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))) :=
            Iris.BI.sep_comm.mp
        _ ⊢ iprop(ownMtStateAuth ms ∗
                  (blockedRegsPool ms ms.nextTid ∗
                   (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))))) :=
            Iris.BI.sep_assoc.mp
        _ ⊢ iprop(ownMtStateAuth ms ∗
                  (ownMtFrag (atTid tid (fragRegs rb)) ∗
                   (blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))))) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
        _ ⊢ iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗
                  (blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))) :=
            Iris.BI.sep_assoc.mpr
    refine (hre.trans (Iris.BI.sep_mono hupd .rfl)).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
    have hwf' : MtStateWf ms1 :=
      mtStateWf_setThread hwf hl hrun hawake (fun hnem => hwf.2.2.2.2.1 tid ts hnem hts) (fun _ h => h)
    have hlive' : match ms1.shared.groupExit with
        | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
        | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
      change match ms.shared.groupExit with | none => _ | some _ => _
      rw [hge]; exact ⟨tid, ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], hrun⟩
    have htn : threadNext ms1 tid = .runnable (pc + 4#64) := by
      rw [threadNext_eq]
      have hth1 : ms1.threads tid = some ts' := by simp [ms1, mkMs, ts', GhostMtState.threads_setThread]
      have hge1 : ms1.shared.groupExit = none := hge
      rw [hge1, hth1]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ts', mkTs, hrun, hawake, hpc]
      rfl
    have hbp : blockedRegsPool ms ms.nextTid = blockedRegsPool ms1 ms1.nextTid :=
      (blockedRegsPool_setThread_awake (ts' := ts') hts hawake hawake).symm
    have hsi1 : iprop(ownMtStateAuth ms1 ∗ blockedRegsPool ms ms.nextTid) ⊢ MtStateInterp onExit ms1 := by
      rw [hbp]
      have h0 := mtStateInterp_intro (onExit := onExit) hwf' hlive'
      simpa only [ms1, mkMs, GhostMtState.shared, GhostMtState.setThread, MtState.setThread, hge,
        Option.isNone_none, ↓reduceIte] using h0
    have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
        else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by simp [ms1, mkMs, GhostMtState.nextTid, GhostMtState.setThread]
    refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
      ⟨hms_raw sve', ghostMtStepRel_setThread ms tid ts',
       Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_setThread rfl⟩)⟩ ?_)
    rw [htn, hite, hne_val]; simp only [↓reduceIte]
    calc iprop((ownMtStateAuth ms1 ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := -Arm64.EAGAIN }))) ∗
               (blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))))
        ⊢ iprop((ownMtStateAuth ms1 ∗ blockedRegsPool ms ms.nextTid) ∗
                (ownMtFrag (atTid tid (fragRegs { rb with x0 := -Arm64.EAGAIN })) ∗
                 ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))) := by
          calc iprop((_ ∗ _) ∗ (_ ∗ _))
              ⊢ iprop(_ ∗ (_ ∗ (_ ∗ _))) := Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ ((_ ∗ _) ∗ _)) := Iris.BI.sep_mono .rfl
                  (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))
            _ ⊢ iprop(_ ∗ (_ ∗ (_ ∗ _))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
            _ ⊢ iprop((_ ∗ _) ∗ (_ ∗ _)) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(MtStateInterp onExit ms1 ∗
                (⌜True⌝ ∗
                 ownMtFrag (atTid tid (fragRegs { rb with x0 := -Arm64.EAGAIN })) ∗
                 ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ∗
                wokenRegsPool ms ms1 tid ms.nextTid ∗ emp) :=
          Iris.BI.sep_mono hsi1 (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mt_sep_pure_intro_l trivial .rfl)
            (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_setThread (ms := ms) (tid := tid) (ts' := ts')) .rfl))))
  · -- Blocking branch (`*uaddr = val`): deposit `fragRegs rb` into `blockedRegsPool`, return `fragPtsTo`!
    let mkTs (sve' : SveState) : ThreadState :=
      { ts with
        futexWait := some rb.x0
        futexBitset := FUTEX_BITSET_MATCH_ANY
        futexPrivate := (rb.x1.truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32
        exclMon := none
        sve := sve' }
    let mkMs (sve' : SveState) : GhostMtState := ms.setThread tid (mkTs sve')
    have hms_raw : ∀ sve', (mkMs sve').ms = ms.ms.setThread os (mkTs sve') := fun sve' => by
      simp [mkMs, GhostMtState.setThread, hos_eq]
    have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
        ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
          ms'_raw = ms.ms.setThread os (mkTs sve') := fun ms'_raw => by
      unfold MtSvcStep MtFutexStep
      have h1 : (SYS_FUTEX == SYS_CLONE) = false := by decide
      have h2 : (SYS_FUTEX == SYS_EXIT) = false := by decide
      have h3 : (SYS_FUTEX == SYS_EXIT_GROUP) = false := by decide
      have h4 : (SYS_FUTEX == SYS_GETTID) = false := by decide
      have h5 : (SYS_FUTEX == SYS_SET_TID_ADDRESS) = false := by decide
      have hnb : ((FUTEX_WAIT &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by decide
      simp only [Program.pureMem, Program.pureWithSvc, hx8, hx0, hx1, hx2, hx3, h1, h2, h3, h4, h5, hcmd, hnb,
        hkey, hallr, hcr, hrd, hne_val,
        Bool.false_eq_true, beq_self_eq_true, bne_self_eq_false, Bool.not_true,
        Bool.true_or, Bool.false_and, ↓reduceIte, mkTs]
    have hstep1 : MtStep Program.pureMem ms.ms os (ms.ms.setThread os (mkTs ts.sve)) :=
      MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
    refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
    refine Iris.BI.forall_intro fun ms'_raw => ?_
    apply Iris.BI.wand_intro
    refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
    have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os (mkTs sve') := by
      cases hmt with
      | exec _ hts' _ _ hfet hnsvc =>
        rw [hts_raw] at hts'; cases hts'
        rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
      | exec_svc _ hts' _ _ _ _ hsvc =>
        rw [hts_raw] at hts'; cases hts'; exact (hsvc_iff ms'_raw).mp hsvc
      | exec_svc_movprfx _ hts' _ _ _ hmp =>
        rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
      | halt_unmapped _ hts' _ _ _ hfet =>
        rw [hts_raw] at hts'; cases hts'
        rw [hfetch] at hfet; cases hfet
      | futex_spurious_wake _ hts' _ hw =>
        rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
      | futex_deadlock_stutter _ hts' _ hw _ =>
        rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
      | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
        rw [hts_raw] at hts'; cases hts'
        rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
      | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
        rw [hts_raw] at hts'; cases hts'
        have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
      | futex_signal_wake _ _ hts' _ hw _ _ =>
        rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    rcases hex with ⟨sve', _, hsve_mp, rfl⟩
    let ts' := mkTs sve'
    let ms1 := mkMs sve'
    refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
    have hrb' : machineRegsOfThread ts' = rb := by
      rw [← hrb]; rfl
    have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
      (f := {}) (f' := {})
      hva (mtSigStateInv_setThread hsig hts rfl rfl)
      (fun f_frame _ _ ⟨hT, hSh, hL, hIc, hZva, hCl⟩ => by
        have hunit : ({} : MtMachineFrag) • f_frame = f_frame := UORA.unit_left_id
        rw [hunit] at hT hSh hL hIc hZva hCl ⊢
        refine ⟨fun t hne_f => ?_, hSh,
          (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms1.toLinuxOsState)
            rfl rfl rfl rfl rfl rfl hSh).mp hL, hIc, hZva, hCl⟩
        obtain ⟨ts0, hts0, htr0⟩ := hT t hne_f
        by_cases ht : t = tid
        · subst ht; rw [hts] at hts0; cases hts0
          exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], htr0⟩
        · exact ⟨ts0, by simp [ms1, mkMs, GhostMtState.threads_setThread, ht, hts0], htr0⟩)
      (fun _ => fun _ => trivial)
      (fun _ => mtDitRel_of_noDit_swap (fun _ => rfl) (fun _ => rfl)
        fun t ts0 ht0 => by
          by_cases h : t = tid
          · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], rfl⟩
          · exact ⟨ts0, by simp [ms1, mkMs, GhostMtState.threads_setThread, h, ht0], rfl⟩)
      (fun _ => mtExclMonUnknownOnly_unit)
      (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
      (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
      (hhw' := fun _ _ hhw => mtHwMonRel_conc_of_shared_eq (ms := ms) (ms' := ms1) rfl rfl
        (exclMonPreserved_setThread_none (ms := ms) (tid := tid) (ts' := ts') rfl) hhw)
    have hupd_auth : (ownMtStateAuth ms : MtIProp) ⊢ |==> ownMtStateAuth ms1 := by
      have hunit_ent : (iprop(emp) : MtIProp) ⊢ ownMtFrag {} := by rw [ownMtFrag_unit]
      refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl hunit_ent)).trans ?_
      exact hupd.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left)
    have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
    have h1 : 1 ≤ tid := Nat.pos_of_ne_zero hne0
    have hlt : tid < ms.nextTid := by
      by_cases h : tid < ms.nextTid
      · exact h
      · exfalso; rw [hwf.2.2.1 tid (Nat.le_of_not_lt h)] at hts; cases hts
    have hwf' : MtStateWf ms1 := by
      refine ⟨hwf.1, by simp [ms1, mkMs, GhostMtState.threads_setThread, hne0.symm, hwf.2.1], fun t ht => ?_,
        fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_, fun _ => ?_,
        GhostMtState.coupled_setThread hc hl hrun, fun t ts0 ht0 => ?_,
        (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
        (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
      · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
        simp [ms1, mkMs, GhostMtState.threads_setThread, hne, hwf.2.2.1 t ht]
      · simp only [ms1, mkMs, GhostMtState.threads_setThread] at ht0
        by_cases ht : (t == tid) = true
        · simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
          subst ht0; exact absurd hrun hne_r
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
          exact hwf.2.2.2.1 t ts0 ht0 hne_r
      · simp only [ms1, mkMs, GhostMtState.threads_setThread] at ht0
        by_cases ht : (t == tid) = true
        · simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
          have hteq : t = tid := beq_iff_eq.mp ht
          subst ht0; subst hteq; exact hwf.2.2.2.2.1 t ts hnem hts
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
          exact hwf.2.2.2.2.1 t ts0 hnem ht0
      · obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.1 hge
        by_cases hm : mainTid = tid
        · subst hm; rw [hts] at hmts; cases hmts
          exact ⟨ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], hrun⟩
        · exact ⟨mts, by simp [ms1, mkMs, GhostMtState.threads_setThread, hm, hmts], hmrun⟩
      · simp only [ms1, mkMs, GhostMtState.threads_setThread] at ht0
        by_cases ht : (t == tid) = true
        · simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
          subst ht0; exact mtStateWf_sigTrampolineDepth hwf tid ts hts
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
          exact mtStateWf_sigTrampolineDepth hwf t ts0 ht0
    have hlive' : match ms1.shared.groupExit with
        | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
        | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
      change match ms.shared.groupExit with | none => _ | some _ => _
      rw [hge]; exact ⟨tid, ts', by simp [ms1, mkMs, ts', GhostMtState.threads_setThread], hrun⟩
    have htn : threadNext ms1 tid = .blocked pc rb := by
      rw [threadNext_eq]
      have hth1 : ms1.threads tid = some ts' := by simp [ms1, mkMs, ts', GhostMtState.threads_setThread]
      have hge1 : ms1.shared.groupExit = none := hge
      rw [hge1, hth1]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ts', mkTs, hrun, hpc]
      rw [← hrb']; rfl
    have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
        else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by simp [ms1, mkMs, GhostMtState.nextTid, GhostMtState.setThread]
    have hins : iprop(blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragRegs rb))) ⊢
        blockedRegsPool ms1 ms1.nextTid := by
      rw [← hrb']
      exact blockedRegsPool_insert_blocked h1 hlt hts hawake hrun rfl
    have hsi1 : iprop(ownMtStateAuth ms1 ∗ blockedRegsPool ms1 ms1.nextTid) ⊢ MtStateInterp onExit ms1 := by
      have h0 := mtStateInterp_intro (onExit := onExit) hwf' hlive'
      simpa only [ms1, mkMs, GhostMtState.shared, GhostMtState.setThread, MtState.setThread, hge,
        Option.isNone_none, ↓reduceIte] using h0
    have hre :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
               ownMtFrag (atTid tid (fragRegs rb)) ∗
               ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ∗
              ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ⊢
          iprop(ownMtStateAuth ms ∗
                (blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗
                ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
      calc iprop((ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) ∗
                 (ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid))
          ⊢ iprop((ownMtStateAuth ms ∗ blockedRegsPool ms ms.nextTid) ∗
                  (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal))))) :=
            Iris.BI.sep_comm.mp
        _ ⊢ iprop(ownMtStateAuth ms ∗
                  (blockedRegsPool ms ms.nextTid ∗
                   (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))))) :=
            Iris.BI.sep_assoc.mp
        _ ⊢ iprop(ownMtStateAuth ms ∗
                  (blockedRegsPool ms ms.nextTid ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗
                  ownMtFrag (atTid tid (fragPtsTo rb.x0 dq (leBytes32 curVal)))) :=
            Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    refine (hre.trans (Iris.BI.sep_mono hupd_auth (Iris.BI.sep_mono hins .rfl))).trans ?_
    refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
    refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
      ⟨hms_raw sve', ghostMtStepRel_setThread ms tid ts',
       Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_setThread rfl⟩)⟩ ?_)
    rw [htn, hite, ite_eq_right_iff.mpr (fun h => absurd h hne_val)]
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hsi1 ?_)
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mt_sep_pure_intro_l rfl .rfl)
      (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono wokenRegsPool_setThread .rfl)))

/-- `SYS_exit` (`93`) on any worker thread (`tid ≠ mainTid`) at arbitrary mask `E`:
    terminates only thread `tid` (`status := .Exited (rb.x0 &&& 0xff#64)`) while `mainTid`
    remains `.Running` (so `isLast = false`, `groupExit` stays `none`, and no `stdout`/`stderr`/
    `fsEntries` ownership is needed). -/
theorem wpOneStep_exit_thread {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (hneMain : tid ≠ mainTid)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(⌜opc = none⌝)) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb⌝ := by
    rw [← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrel_r := mtMachineRelProp_mono_right hrel
    have hrb_single := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel_r).2.1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
      have h1 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
        simpa [projectTid_atTid] using hrb_single
      exact h1.1
    exact ⟨hva, hsig, hmov, hfetch, hrb⟩
  refine (assert_pure_mt hagree).trans (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_EXIT := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hcct : ts.clearChildTid = none := hwf.2.2.2.2.1 tid ts hneMain hts
  obtain ⟨mts, hmts, hmrun⟩ := hwf.2.2.2.2.2.1 hge
  have hnotLast : ¬ ms.ms.noOtherLiveThreads os := by
    rw [GhostMtState.coupled_noOtherLiveThreads_iff hc hl hrun]
    intro hno
    exact hno mainTid mts hneMain.symm hmts hmrun
  let code : BitVec 64 := rb.x0 &&& 0xff#64
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
  let mkMs (sve' : SveState) : GhostMtState := ms.exitThread tid (mkTs sve') ms.shared.mem false none
  have hms_raw : ∀ sve', (mkMs sve').ms = ms.ms.setThread os (mkTs sve') := fun sve' => by
    unfold mkMs GhostMtState.exitThread MtState.setThread
    simp only [hos_eq, Bool.false_eq_true, ↓reduceIte]
    cases hms : ms.ms with
    | mk sh th =>
      cases sh with
      | mk base ic =>
        cases base
        simp only [GhostMtState.shared, hms] at hge ⊢
        congr 1; congr 1; congr 1; exact hge.symm
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os (mkTs sve') := fun ms'_raw => by
    unfold MtSvcStep MtExitThreadStep
    have h1 : (SYS_EXIT == SYS_CLONE) = false := by decide
    simp only [Program.pureMem, Program.pureWithSvc, hx8, hx0, hcct, h1, Bool.and_false, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨isLast, sve', hsve, hmp, hisLast, hms'⟩
      have hisF : isLast = false := by
        cases isLast with
        | false => rfl
        | true => exact False.elim (hnotLast (hisLast.mp rfl))
      subst hisF
      exact ⟨sve', hsve, hmp, by simpa [MtState.setThread, mkTs, code, hcct] using hms'⟩
    · rintro ⟨sve', hsve, hmp, hms'⟩
      refine ⟨false, sve', hsve, hmp, Iff.intro (fun h => nomatch h) (fun h => False.elim (hnotLast h)), ?_⟩
      simpa [MtState.setThread, mkTs, code, hcct] using hms'
  have hstep1 : MtStep Program.pureMem ms.ms os (ms.ms.setThread os (mkTs ts.sve)) :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ms'_raw = ms.ms.setThread os (mkTs sve') := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', _, hsve_mp, rfl⟩
  let ts' := mkTs sve'
  let ms1 := mkMs sve'
  have hth1 : ∀ t, ms1.threads t = if t == tid then some ts' else ms.threads t := fun t => by
    unfold ms1 mkMs GhostMtState.threads GhostMtState.exitThread
    by_cases h : t = tid <;> simp [h, ts']
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
    rw [hth1] at ht0
    by_cases h : t = tid
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hsig.2 t ts hts
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hsig.2 t ts0 ht0
  have hupd := ownMtStateAuth_update_alloc (Extra := DefaultExtra) (ms := ms) (ms' := ms1) (f' := {})
    hva hsig1 (fun f_frame _ _ hrel => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      exact mtMachineRelProp_setThread_groupExit (ms' := ms1) (ts' := ts')
        hts rfl rfl rfl rfl rfl rfl rfl rfl hth1 rfl rfl rfl rfl rfl rfl f_frame hrel)
    (hdit' := fun ff hdit => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtDitRel_of_threads_dit_eq hdit fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by rw [hth1]; simp, rfl⟩
        · exact ⟨ts0, by rw [hth1]; simp [h, ht0], rfl⟩)
    (hfpcr' := fun hfpcr t ts0 ht0 => by
      rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hfpcr t ts hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hfpcr t ts0 ht0)
    (hmov' := fun hmov t ts0 ht0 => by
      rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hsve_mp
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hmov t ts0 ht0)
    (hhw' := fun ff _ hhw => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtHwMonRel_conc_of_shared_eq (ms := ms) (ms' := ms1) rfl rfl
        (exclMonPreservedOrCleared_exitThread (ms := ms) (tid := tid) (ts' := ts') (groupExit' := none) rfl) hhw)
  refine (Iris.BI.sep_elim_right.trans hupd).trans (Iris.BIUpdate.mono ?_)
  rw [ownMtFrag_unit]
  refine Iris.BI.sep_elim_left.trans ?_
  have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
  have hlt : tid < ms.nextTid := by
    by_cases h : tid < ms.nextTid
    · exact h
    · exfalso; rw [hwf.2.2.1 tid (Nat.le_of_not_lt h)] at hts; cases hts
  have hwf' : MtStateWf ms1 := by
    refine ⟨hwf.1, by rw [hth1]; simp [hne0.symm, hwf.2.1], fun t ht => ?_,
      fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_, fun _ => ?_,
      GhostMtState.coupled_exitThread hc hl hrun (by simp [mkTs]),
      fun t ts0 ht0 => ?_,
      (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
      (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
    · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
      rw [hth1]; simp [hne, hwf.2.2.1 t ht]
    · rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; rfl
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hwf.2.2.2.1 t ts0 ht0 hne_r
    · rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hcct
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hwf.2.2.2.2.1 t ts0 hnem ht0
    · exact ⟨mts, by rw [hth1]; simp [hneMain.symm, hmts], hmrun⟩
    · rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact mtStateWf_sigTrampolineDepth hwf t ts hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact mtStateWf_sigTrampolineDepth hwf t ts0 ht0
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    change ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
    exact ⟨mainTid, mts, by rw [hth1]; simp [hneMain.symm, hmts], hmrun⟩
  have htnpc : threadNextPc ms1 tid = none := by
    rw [threadNextPc_eq]
    have hge1 : ms1.shared.groupExit = none := rfl
    have hts1 : ms1.threads tid = some ts' := by rw [hth1]; simp
    rw [hge1, hts1]
    rfl
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    split
    · rfl
    · contradiction
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms_raw sve', ghostMtStepRel_exitThread ms tid ts' ms.shared.mem false none,
     Or.inr (Or.inl ⟨rfl, exclMonPreservedOrCleared_exitThread rfl⟩),
     noFutexChange_exitThread_awake hts hawake rfl⟩ ?_)
  rw [hite]
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro htnpc) .rfl)

/-- `SYS_exit_group` (`94`) on any thread `tid` at arbitrary mask `E`: immediately terminates
    the whole process with exit code `rb.x0 &&& 0xff#64`, certifying `onExit` from
    `fragStdout`, `fragStderr`, and `fragFsEntries`. -/
theorem wpOneStep_exit_group {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none,
               stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries))) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(⌜opc = none⌝)) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragStdout outBytes)) ∗
              ownMtFrag (atTid tid (fragStderr errBytes)) ∗
              ownMtFrag (atTid tid (fragFsEntries dq entries))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb ∧
         ProcessOutcome.traceStreamBytes .stdout ms.shared.trace = outBytes ∧
         ProcessOutcome.traceStreamBytes .stderr ms.shared.trace = errBytes ∧
         ms.shared.fs.entries = entries⌝ := by
    rw [← ownMtFrag_op, ← ownMtFrag_op, ← ownMtFrag_op, ← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel
    have hrest1 := mtMachineRelProp_mono_right hrel
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
    simp only [projectTid_op, projectTid_atTid] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hrest2 := machineRelProp_mono hs1 ⟨_, ORA.comm⟩
    have hout : ProcessOutcome.traceStreamBytes .stdout ms.shared.trace = outBytes :=
      (exclOptRel_op_some_frame_none hrest2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
    have hrest3 := machineRelProp_mono hrest2 ⟨_, ORA.comm⟩
    have herr : ProcessOutcome.traceStreamBytes .stderr ms.shared.trace = errBytes :=
      (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
    have hrest4 := machineRelProp_mono hrest3 ⟨_, ORA.comm⟩
    have hfs_rel : ms.shared.fs.entries = entries := by
      rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _, _, _⟩
      obtain ⟨v, hvEq, hvRel⟩ := hr_fs4.2
      have hv : FsView.plain entries = v :=
        DiscreteVal.mk.inj (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hvEq))
      subst hv
      exact hvRel.1
    exact ⟨hva, hsig, hmov, hfetch, hrb, hout, herr, hfs_rel⟩
  refine (assert_pure_mt hagree).trans
    (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb, hout, herr, hent⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_EXIT_GROUP := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  let code : BitVec 64 := rb.x0 &&& 0xff#64
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
  let mkMs (sve' : SveState) : GhostMtState :=
    ms.exitThread tid (mkTs sve') ms.shared.mem false (some (.Exited code))
  have hms_raw : ∀ sve', (mkMs sve').ms = {
      ms.ms with
      shared := { ms.shared with groupExit := some (.Exited code) }
      threads := fun t => if t == os then some (mkTs sve') else ms.ms.threads t } := fun sve' => by
    unfold mkMs GhostMtState.exitThread
    simp [hos_eq, GhostMtState.shared]
  have hsvc_iff : ∀ ms'_raw, MtSvcStep Program.pureMem ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = (mkMs sve').ms := fun ms'_raw => by
    unfold MtSvcStep MtExitGroupStep
    have h1 : (SYS_EXIT_GROUP == SYS_CLONE) = false := by decide
    have h2 : (SYS_EXIT_GROUP == SYS_EXIT) = false := by decide
    simp only [Program.pureMem, Program.pureWithSvc, hx8, hx0, h1, h2, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, hms_raw]
    rfl
  have hstep1 : MtStep Program.pureMem ms.ms os (mkMs ts.sve).ms :=
    MtStep.exec_svc hge hts_raw hrun hawake hfetch hnomp ((hsvc_iff _).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ms'_raw = (mkMs sve').ms := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_raw] at hts'; cases hts'
      exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', _, hsve_mp, rfl⟩
  let ts' := mkTs sve'
  let ms1 := mkMs sve'
  have hth1 : ∀ t, ms1.threads t = if t == tid then some ts' else ms.threads t := fun t => by
    unfold ms1 mkMs GhostMtState.threads GhostMtState.exitThread
    by_cases h : t = tid <;> simp [h, ts']
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
    rw [hth1] at ht0
    by_cases h : t = tid
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hsig.2 t ts hts
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hsig.2 t ts0 ht0
  have hupd := ownMtStateAuth_update_alloc (Extra := DefaultExtra) (ms := ms) (ms' := ms1) (f' := {})
    hva hsig1 (fun f_frame _ _ hrel => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      exact mtMachineRelProp_setThread_groupExit (ms' := ms1) (ts' := ts')
        hts rfl rfl rfl rfl rfl rfl rfl rfl hth1 rfl rfl rfl rfl rfl rfl f_frame hrel)
    (hdit' := fun ff hdit => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtDitRel_of_threads_dit_eq hdit fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts', by rw [hth1]; simp, rfl⟩
        · exact ⟨ts0, by rw [hth1]; simp [h, ht0], rfl⟩)
    (hfpcr' := fun hfpcr t ts0 ht0 => by
      rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hfpcr t ts hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hfpcr t ts0 ht0)
    (hmov' := fun hmov t ts0 ht0 => by
      rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hsve_mp
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hmov t ts0 ht0)
    (hhw' := fun ff _ hhw => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtHwMonRel_conc_of_shared_eq (ms := ms) (ms' := ms1) rfl rfl
        (exclMonPreservedOrCleared_exitThread (ms := ms) (tid := tid) (ts' := ts')
          (groupExit' := some (.Exited code)) rfl) hhw)
  refine (Iris.BI.sep_elim_right.trans hupd).trans (Iris.BIUpdate.mono ?_)
  rw [ownMtFrag_unit]
  refine Iris.BI.sep_elim_left.trans ?_
  have hwf' : MtStateWf ms1 := by
    have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
    have hlt : tid < ms.nextTid := by
      by_cases h : tid < ms.nextTid
      · exact h
      · exfalso; have := hwf.2.2.1 tid (Nat.le_of_not_lt h); rw [this] at hts; cases hts
    refine ⟨hwf.1, by rw [hth1]; simp [hne0.symm, hwf.2.1], fun t ht => ?_,
      fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_,
      fun hge1 => by simp [ms1, mkMs, GhostMtState.shared, GhostMtState.exitThread] at hge1,
      GhostMtState.coupled_exitThread hc hl hrun (by simp [mkTs]),
      fun t ts0 ht0 => ?_,
      (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
      (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
    · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
      rw [hth1]; simp [hne, hwf.2.2.1 t ht]
    · rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; rfl
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hwf.2.2.2.1 t ts0 ht0 hne_r
    · rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hwf.2.2.2.2.1 t ts hnem hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hwf.2.2.2.2.1 t ts0 hnem ht0
    · rw [hth1] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact mtStateWf_sigTrampolineDepth hwf t ts hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact mtStateWf_sigTrampolineDepth hwf t ts0 ht0
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    simp only [ms1, mkMs, GhostMtState.shared, GhostMtState.exitThread]
    let out := ProcessOutcome.ofOsState code ms1.toLinuxOsState
    refine ⟨out, Or.inl ⟨code, by simp [MtState.procStatus], rfl⟩, ?_⟩
    have htr : ms1.toLinuxOsState.trace = ms.shared.trace := rfl
    have hfs : ms1.toLinuxOsState.fs = ms.shared.fs := rfl
    simp only [out, ProcessOutcome.ofOsState, htr, hfs, hout, herr]
    exact hexit ms.shared.fs hent
  have htnpc : threadNextPc ms1 tid = none := by
    rw [threadNextPc_eq]; simp [ms1, mkMs, GhostMtState.shared, GhostMtState.exitThread]
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    split
    · rfl
    · contradiction
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨rfl, ghostMtStepRel_exitThread ms tid ts' ms.shared.mem false (some (.Exited code)),
     Or.inl (by simp [ms1, mkMs, GhostMtState.shared, GhostMtState.exitThread]),
     noFutexChange_exitThread_awake hts hawake rfl⟩ ?_)
  rw [hite]
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro htnpc) .rfl)

/-- Fatal-signal non-threading `SVC #0` step in `wpOneStep` (terminating the process via
    `ExecStatus.Signaled sig` and certifying `onExit`). -/
theorem wpOneStep_fatal_signal_svc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {f_rest : MachineFrag}
    (halign : pc.toNat % 4 = 0)
    (hns : isMtSpecialSyscall rb.x8 = false)
    (hnot_rtsig : rb.x8 ≠ SYS_RT_SIGACTION)
    (hstep_sig : ∀ (s : State) (f_frame : MachineFrag),
      s.status = .Running → s.pc = pc → UserVaMapped s.mem → SigStateInvCore s.os →
      s.sve.pendingMovprfx = none →
      Program.pureMem.fetchState s = some (.system false 0#16) →
      MachineRelProp s ((fragCodeAt pc (leBytes32 svc0Word) • (fragRegs rb • f_rest)) • f_frame) →
      (∃ s', Step Program.pureMem s s') ∧
      ∀ s', Step Program.pureMem s s' →
        ∃ sig : BitVec 7,
          s'.status = .Signaled sig ∧
          UserVaMapped s'.mem ∧
          SigStateInvCore s'.os ∧
          MachineRelProp s' ({} • f_frame) ∧
          onExit { exitCode := 128#64 + sig.zeroExtend 64, signal := some sig.toNat,
                   stdout := ProcessOutcome.traceStreamBytes .stdout s'.trace,
                   stderr := ProcessOutcome.traceStreamBytes .stderr s'.trace,
                   fs := s'.fs }) :
    ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word) • (fragRegs rb • f_rest))) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(⌜opc = none⌝)) := by
  let f := fragCodeAt pc (leBytes32 svc0Word) • (fragRegs rb • f_rest)
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      Iris.BI.BIBase.Entails (PROP := MtIProp)
        iprop(ownMtFrag (atTid tid f) ∗ ownMtStateAuth ms)
        iprop(⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
         ts.sve.pendingMovprfx = none ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         IsNonMtSpecialInst (.system false 0#16) (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s') ∧
         (∀ s', Step Program.pureMem (ms.toThreadSingle ts) s' → ∃ sig : BitVec 7, s'.status = .Signaled sig)⌝) := by
    refine ((Iris.BI.and_intro (Iris.BI.sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _))
      (Iris.BI.sep_elim_right.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov_mt⟩
    have hmov : ts.sve.pendingMovprfx = none := hmov_mt tid ts hts
    have hrel_sp : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 svc0Word)) • atTid tid (fragRegs rb • f_rest)) := by
      rwa [← atTid_op]
    have hfetch := fetchState_of_mtRel hts hpc halign decode_svc0Word hrel_sp
    have hrest := mtMachineRelProp_mono_right hrel_sp
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest).2.1
    simp only [projectTid_atTid] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = rb.x8 := by
      rw [← MachineRegs.readReg64_ofState, hrb]; rfl
    have hnsInst : IsNonMtSpecialInst (.system false 0#16) (ms.toThreadSingle ts) := by
      rw [isNonMtSpecialInst_eq, isMtSpecialSvc_eq, hx8]
      exact Or.inr ⟨rfl, by rw [hns, beq_false_of_ne hnot_rtsig]; rfl⟩
    have hsingle : MachineRelProp (ms.toThreadSingle ts) (f • {}) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      have h2 : MachineRelProp (ms.toThreadSingle ts) f := by simpa [projectTid_atTid] using h1
      have hunit : ({} : MachineFrag) = UORA.unit := rfl
      rw [hunit, ORA.comm.trans UORA.unit_left_id]; exact h2
    exact ⟨hva, hsig, hmov, hfetch, hnsInst,
      (hstep_sig (ms.toThreadSingle ts) {} hrun hpc hva (mtSigStateInv_toThreadSingle hsig hts) hmov hfetch hsingle).1,
      fun s' hst' =>
        let ⟨sig, hsig_st, _, _, _, _⟩ :=
          (hstep_sig (ms.toThreadSingle ts) {} hrun hpc hva (mtSigStateInv_toThreadSingle hsig hts) hmov hfetch hsingle).2 s' hst'
        ⟨sig, hsig_st⟩⟩
  refine (assert_pure_mt hagree).trans (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hnsInst, hprog, hall_sig⟩ => ?_)
  have hfmem : Program.pureMem.fetchMem ms.shared.mem ts.pc = some (.system false 0#16) := by
    unfold CpuProgram.fetchState at hfetch
    split at hfetch
    · cases hfetch
    · exact hfetch
  have hspm_ok : (.system false 0#16 : Instr) = .system false 0#16 →
      (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK →
      (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Running ∨
      ∃ sig, (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Signaled sig := by
    intro _ hx8_spm
    obtain ⟨s', hst'⟩ := hprog
    obtain ⟨sig, hsig_st⟩ := hall_sig s' hst'
    right; refine ⟨sig, ?_⟩
    cases hst' with
    | exec _ hf hnsvc _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
    | exec_svc _ _ _ hsvc =>
      rcases hsvc with ⟨sRaw, sve', hsraw, _, _, rfl⟩
      have hfind : Syscall.standardTable.find? (·.1 == SYS_RT_SIGPROCMASK) =
          some (SYS_RT_SIGPROCMASK, SvcRel.ofFn Arm64.execRtSigprocmask) := rfl
      have hdet : sRaw = Arm64.execRtSigprocmask (ms.toThreadSingle ts) :=
        syscall_standard_of_det_fn hx8_spm hfind hsraw
      subst hdet; exact hsig_st
    | exec_svc_movprfx _ _ hmp =>
      have h0 : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmov
      rw [h0] at hmp; cases hmp
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  refine mt_sep_pure_intro_l (mtStep_nonSpecial_progress hva
    (mtStateWf_monoNs hwf) hge hts_raw hrun hawake hfmem hnsInst hprog) ?_
  refine Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  obtain ⟨s', newMon, invOthers, preserveFb, hst_single, hms'_eq, hfb_run, hnewMon, _⟩ :=
    mtStep_nonSpecial_inv hva (mtStateWf_isDeliverableSig_false hwf hsig hts)
      (mtStateWf_sharedSigPending hwf) (mtStateWf_monoNs hwf)
      (fun t tts ht htrun => by
        obtain ⟨lt, hlt⟩ := (mtStateWf_coupled hwf).2.2.2 t tts ht htrun
        exact (hsig.2 lt tts (by simp [GhostMtState.threads, hlt])).2)
      hspm_ok hts_raw hawake hfmem hnsInst hmt
  have hfb_false : preserveFb = false := by
    cases hfb : preserveFb with
    | false => rfl
    | true =>
      obtain ⟨sig, hsig_st⟩ := hall_sig s' hst_single
      rw [hfb_run hfb] at hsig_st; cases hsig_st
  subst hfb_false
  simp only [Bool.false_eq_true, ↓reduceIte] at hms'_eq
  let ms1 := ms.applyThreadSingle tid ts s' newMon invOthers
  have hms1_raw : ms1.ms = ms'_raw := by
    rw [hms'_eq]; simp [ms1, GhostMtState.applyThreadSingle, hos_eq]
  have hsingle0 : Iris.BI.BIBase.Entails (PROP := MtIProp)
      iprop(ownMtFrag (atTid tid f) ∗ ownMtStateAuth ms)
      iprop(⌜∃ sig : BitVec 7,
        s'.status = .Signaled sig ∧
        UserVaMapped s'.mem ∧
        SigStateInvCore s'.os ∧
        onExit { exitCode := 128#64 + sig.zeroExtend 64, signal := some sig.toNat,
                 stdout := ProcessOutcome.traceStreamBytes .stdout s'.trace,
                 stderr := ProcessOutcome.traceStreamBytes .stderr s'.trace,
                 fs := s'.fs }⌝) := by
    refine (Iris.BI.sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono ?_)
    rintro ⟨_, _, hrel⟩
    have hsingle : MachineRelProp (ms.toThreadSingle ts) (f • {}) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      have h2 : MachineRelProp (ms.toThreadSingle ts) f := by simpa [projectTid_atTid] using h1
      have hunit : ({} : MachineFrag) = UORA.unit := rfl
      rw [hunit, ORA.comm.trans UORA.unit_left_id]; exact h2
    obtain ⟨sig, hsig_st, hva', hsig', _, hex⟩ :=
      (hstep_sig (ms.toThreadSingle ts) {} hrun hpc hva (mtSigStateInv_toThreadSingle hsig hts) hmov hfetch hsingle).2 s' hst_single
    exact ⟨sig, hsig_st, hva', hsig', hex⟩
  refine (assert_pure_mt hsingle0).trans (mt_sep_pure_elim_l fun ⟨sig, hsig_st, hva', hsig', hex⟩ => ?_)
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  have hdit_eq : s'.dit = ts.dit := step_pureMem_dit_of_isNonMtSpecialInst hfmem hnsInst hst_single
  have hfpcr_eq : s'.fpcr = ts.fpcr := by
    cases hst_single with
    | exec _ hf hnsvc _ =>
      rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
    | exec_svc _ _ _ hsvc => exact evalSvcRel_standard_fpcr_eq hsvc
    | exec_svc_movprfx _ _ _ => rfl
    | halt_unmapped _ _ => rfl
  have hzva_eq : s'.zvaGranule = ms.shared.zvaGranule := by
    cases hst_single with
    | exec _ hf hnsvc _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
    | exec_svc _ _ _ hsvc =>
      rcases hsvc with ⟨_, _, _, _, _, rfl⟩; rfl
    | exec_svc_movprfx _ _ _ => rfl
    | halt_unmapped _ _ => rfl
  have hcl_eq : s'.cacheLine = ms.shared.cacheLine := by
    cases hst_single with
    | exec _ hf hnsvc _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
    | exec_svc _ _ _ hsvc =>
      rcases hsvc with ⟨_, _, _, _, _, rfl⟩; rfl
    | exec_svc_movprfx _ _ _ => rfl
    | halt_unmapped _ _ => rfl
  have hcpu_eq : s'.cpu = ms.shared.cpu := by
    cases hst_single with
    | exec _ hf hnsvc _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
    | exec_svc _ _ _ hsvc =>
      rcases hsvc with ⟨_, _, _, _, _, rfl⟩; rfl
    | exec_svc_movprfx _ _ _ => rfl
    | halt_unmapped _ _ => rfl
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨hsig'.2.2, fun t ts0 ht0 => ?_⟩
    by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at ht0; cases ht0
      exact ⟨hsig'.1, hsig'.2.1⟩
    · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at ht0
      cases invOthers with
      | false => exact hsig.2 t ts0 ht0
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at ht0
        rcases ht0 with ⟨ts1, hprev, rfl⟩
        exact hsig.2 t ts1 hprev
  let ts1 : ThreadState :=
    { regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc,
      pstate := s'.pstate, tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr,
      tbi0 := s'.tbi0, dit := s'.dit,
      exclFails := s'.exclFails, sve := s'.sve, exclMon := newMon, status := s'.status,
      sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
      clearChildTid := ts.clearChildTid, futexWait := none,
      sigTrampolineDepth := ts.sigTrampolineDepth }
  have hts1 : ms1.threads tid = some ts1 :=
    GhostMtState.threads_applyThreadSingle_self ms tid ts s' newMon invOthers
  have hupd := ownMtStateAuth_frag_update (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
    (f := atTid tid f) (f' := {}) hva' hsig1
    (fun f_frame _ _ hrel => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      have hrel_single := (mtMachineRelProp_threadSingle_iff hts (atTid tid f • f_frame)).mp hrel
      have hproj : projectTid tid (atTid tid f • f_frame) = f • projectTid tid f_frame := by
        rw [projectTid_op, projectTid_atTid]
      rw [hproj] at hrel_single
      obtain ⟨_, _, _, _, hrel_s', _⟩ :=
        (hstep_sig (ms.toThreadSingle ts) (projectTid tid f_frame) hrun hpc hva (mtSigStateInv_toThreadSingle hsig hts) hmov hfetch hrel_single.2.1).2 s' hst_single
      have hrel_s'_clean : MachineRelProp s' (projectTid tid f_frame) := by
        have hu : ({} : MachineFrag) • projectTid tid f_frame = projectTid tid f_frame := UORA.unit_left_id
        rwa [hu] at hrel_s'
      have hrel_f_pre := (mtMachineRelProp_threadSingle_iff hts f_frame).mp (mtMachineRelProp_mono_right hrel)
      have hrel_f' := (mtMachineRelProp_threadSingle_iff hts1 f_frame).mpr
      refine hrel_f' ⟨hrel_f_pre.1, hrel_s'_clean, ?_, hrel_f_pre.2.2.2⟩
      intro t hne_t hne_f
      obtain ⟨ts0, hts0, htr0⟩ := hrel_f_pre.2.2.1 t hne_t hne_f
      rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne_t]
      cases invOthers with
      | false => exact ⟨ts0, hts0, htr0⟩
      | true => exact ⟨ts0.invalidateExclMonIfChanged ms.shared.mem s'.mem, by simp [hts0], htr0⟩)
    (fun _ => mtTpidrDiscardOnly_unit)
    (fun f_frame hdit => by
      have hunit : ({} : MtMachineFrag) • f_frame = f_frame := UORA.unit_left_id
      rw [hunit]
      refine mtDitRel_of_threads_dit_eq (mtDitRel_mono_right hdit) fun t ts0 hts0 => ?_
      by_cases ht : t = tid
      · subst ht; rw [hts] at hts0; cases hts0
        exact ⟨ts1, hts1, hdit_eq⟩
      · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht]
        cases invOthers with
        | false => exact ⟨ts0, hts0, rfl⟩
        | true => exact ⟨ts0.invalidateExclMonIfChanged ms.shared.mem s'.mem, by simp [hts0], rfl⟩)
    (fun _ => mtExclMonUnknownOnly_unit)
    (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr_eq)
    (hmov' := fun hmov => by
      have hmov_eq : s'.sve.pendingMovprfx = none := by
        cases hst_single with
        | exec _ hf hnsvc _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
        | exec_svc _ _ _ hsvc => rcases hsvc with ⟨_, _, _, _, hmp, rfl⟩; exact hmp
        | exec_svc_movprfx _ _ hmp =>
          have h0 : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmov tid ts hts
          rw [h0] at hmp; cases hmp
        | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
      exact mtMovprfxInv_applyThreadSingle hts hmov hmov_eq)
    (hhw' := fun ff _ hhw => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtHwMonRel_conc_of_shared_eq (ms := ms) (ms' := ms1) hzva_eq hcl_eq
        (exclMonPreservedOrCleared_applyThreadSingle hts hnewMon) (mtHwMonRel_mono_right hhw)
        (hcpu := hcpu_eq))
  refine (Iris.BI.sep_comm.mp.trans hupd).trans (Iris.BIUpdate.mono ?_)
  rw [ownMtFrag_unit]
  refine Iris.BI.sep_elim_left.trans ?_
  have hge1 : ms1.shared.groupExit = some (.Signaled sig) := by
    dsimp only [ms1, GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle]
    rw [hsig_st]
  have hwf' : MtStateWf ms1 := by
    have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
    have hlt : tid < ms.nextTid := by
      by_cases h : tid < ms.nextTid
      · exact h
      · exfalso; rw [hwf.2.2.1 tid (Nat.le_of_not_lt h)] at hts; cases hts
    refine ⟨hwf.1, ?_, fun t ht => ?_, fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_,
      (fun hge' => by rw [hge1] at hge'; cases hge'),
      GhostMtState.coupled_applyThreadSingle hc hl hrun,
      fun t ts0 ht0 => ?_,
      (by change ms.shared.sharedSigPending = 0#64; exact mtStateWf_sharedSigPending hwf),
      (by change ms.shared.monoNs = none; exact mtStateWf_monoNs hwf)⟩
    · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne0.symm]
      cases invOthers <;> simp [hwf.2.1]
    · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
      rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne]
      cases invOthers <;> simp [hwf.2.2.1 t ht]
    · by_cases ht : t = tid
      · subst ht; rw [GhostMtState.threads_applyThreadSingle_self] at ht0; cases ht0; rfl
      · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at ht0
        cases invOthers with
        | false => exact hwf.2.2.2.1 t ts0 ht0 hne_r
        | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at ht0
          rcases ht0 with ⟨ts1, hprev, rfl⟩; exact hwf.2.2.2.1 t ts1 hprev hne_r
    · by_cases ht : t = tid
      · subst ht; rw [GhostMtState.threads_applyThreadSingle_self] at ht0; cases ht0
        exact hwf.2.2.2.2.1 t ts hnem hts
      · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at ht0
        cases invOthers with
        | false => exact hwf.2.2.2.2.1 t ts0 hnem ht0
        | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at ht0
          rcases ht0 with ⟨ts1, hprev, rfl⟩; exact hwf.2.2.2.2.1 t ts1 hnem hprev
    · by_cases ht : t = tid
      · subst ht; rw [GhostMtState.threads_applyThreadSingle_self] at ht0; cases ht0
        exact mtStateWf_sigTrampolineDepth hwf t ts hts
      · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at ht0
        cases invOthers with
        | false => exact mtStateWf_sigTrampolineDepth hwf t ts0 ht0
        | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at ht0
          rcases ht0 with ⟨ts1, hprev, rfl⟩; exact mtStateWf_sigTrampolineDepth hwf t ts1 hprev
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    rw [hge1]
    let out := ProcessOutcome.ofOsSignal sig ms1.toLinuxOsState
    refine ⟨out, Or.inr ⟨sig, by simp only [MtState.procStatus, SharedLinuxState.procStatus]; rw [show ms1.ms.shared.groupExit = some (.Signaled sig) from hge1], rfl⟩, ?_⟩
    exact hex
  have htnpc : threadNextPc ms1 tid = none := by
    rw [threadNextPc_eq, hge1]; rfl
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    have hnt : ms1.nextTid = ms.nextTid := rfl
    simp [hnt]
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms1_raw, ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers,
     Or.inl (by simp [hge1]), noFutexChange_applyThreadSingle hts hawake⟩ ?_)
  rw [hite]
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro htnpc) .rfl)

/-- First-thread-spawn `SYS_clone` (`220`) in `wpOneStep`, consuming `singleThread (.own 1)` and
    transitioning to persistent `multiThreaded` (delegating directly to
    `MtWpUnified.wpOneStepModeStop_clone_first_excl`). -/
theorem wpOneStep_clone_first {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    {sas : SigAltStack} {sm : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          (∀ childTid : Tid,
            ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             ownMtFrag (atTid childTid (fragRegs childRb)) ∗
             ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
            mtWp onExit childTid ⊤ (pc + 4#64))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              ((∃ retTid : Tid,
                  ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                  multiThreaded ∗
                  ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }))) ∨
               (∃ err : BitVec 64,
                  ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                  singleThread (.own 1) ∗
                  ownMtFrag (atTid tid (fragRegs { rb with x0 := err })))))) := by
  intro childRb childTp
  rw [wpOneStep_eq, wpOneStepMt_eq]
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  -- Frame `∃ r, exclMonAt tid r` through `wpOneStepModeStop_clone_first_excl` and duplicate `erasedTrace`
  have hdup : erasedTrace (Extra := DefaultExtra) ⊢ iprop(erasedTrace ∗ erasedTrace) :=
    Iris.BI.persistent_sep_dup_mp
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdup) .rfl).trans ?_
  let childWp := wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit))
  let PostCore : ThreadNextU → MtIProp := fun tn => match tn with
    | .runnable pc' => iprop(⌜some pc' = some (pc + 4#64)⌝ ∗
        ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
        ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
        ownMtFrag (atTid tid (fragSigMask sm)) ∗
        ((∃ retTid : Tid,
            ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗
            ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }))) ∨
         (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
          singleThread (.own 1) ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := err })))))
    | _ => iprop(⌜False⌝)
  have hcore := wpOneStepModeStop_clone_first_excl (Extra := DefaultExtra) (m := .div)
    (prog := Program.pureMem) (stop := termStop (exitedOnly onExit))
    (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    (P_tc := erasedTrace) (Q_tc := erasedTrace) (childWp := childWp) (Post := PostCore)
    rfl halign hnr hflags hsupp hnoPtid hnoClrCtid
    (fun os ms ms' _ => traceChanStep_erased (mtStepEffects Program.pureMem ms os ms'))
  have hpre :
      iprop(((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              singleThread (.own 1) ∗
              (∀ childTid : Tid,
                ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
                (multiThreaded ∗
                 ownMtFrag (atTid childTid (fragRegs childRb)) ∗
                 ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
                 ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                 ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                 ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
                mtWp onExit childTid ⊤ (pc + 4#64))) ∗
             (erasedTrace ∗ erasedTrace)) ∗
            (∃ r : ExclRes, exclMonAt tid r)) ⊢
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               tpidrOwnAt tid dq tp ∗
               ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
               ownMtFrag (atTid tid (fragSigMask sm)) ∗
               singleThread (.own 1) ∗
               erasedTrace ∗
               (∀ childTid : Tid,
                 ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
                 (multiThreaded ∗
                  regsOwnAt childTid childRb ∗
                  tpidrOwnAt childTid .discard childTp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
                  exclMonAt childTid none) -∗ childWp childTid ⊤ (pc + 4#64)) ∗
               ((tpidrOwnAt tid dq tp ∗
                 ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗
                 erasedTrace ∗
                 ((∃ retTid : Tid,
                     ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                     multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
                  (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                     singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
                PostCore (.runnable (pc + 4#64)))) ∗
              (∃ r : ExclRes, exclMonAt tid r)) := by
    refine Iris.BI.sep_mono ?_ .rfl
    have hchild_lift :
        iprop((∀ childTid : Tid,
                ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
                (multiThreaded ∗
                 ownMtFrag (atTid childTid (fragRegs childRb)) ∗
                 ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
                 ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                 ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                 ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
                mtWp onExit childTid ⊤ (pc + 4#64)) ∗ erasedTrace) ⊢
          iprop(∀ childTid : Tid,
                 ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
                 (multiThreaded ∗
                  regsOwnAt childTid childRb ∗
                  tpidrOwnAt childTid .discard childTp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
                  exclMonAt childTid none) -∗ childWp childTid ⊤ (pc + 4#64)) := by
      refine Iris.BI.forall_intro fun childTid => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.forall_elim childTid) .rfl) .rfl) .rfl).trans ?_
      refine (Iris.BI.sep_mono swap3 .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans ?_
      have hsplit :
          Iris.BI.BIBase.Entails (PROP := MtIProp)
            iprop(multiThreaded ∗ regsOwnAt childTid childRb ∗ tpidrOwnAt childTid .discard childTp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none)
            iprop((multiThreaded ∗ ownMtFrag (atTid childTid (fragRegs childRb)) ∗
                   ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
                   ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                   ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                   ownMtFrag (atTid childTid (fragSigPending 0#64))) ∗ exclMonAt childTid none) := by
        simp only [regsOwnAt_eq, tpidrOwnAt_eq]
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)).trans ?_
        exact (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono .rfl hsplit).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (swap3.trans (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)) .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (mtWp_to_wpStop (r := none))
    have hparent_cont :
        (iprop(emp) : MtIProp) ⊢
          iprop((tpidrOwnAt tid dq tp ∗
                 ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗
                 erasedTrace ∗
                 ((∃ retTid : Tid,
                     ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                     multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
                  (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                     singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
                PostCore (.runnable (pc + 4#64))) := by
      apply Iris.BI.wand_intro
      refine Iris.BI.emp_sep.mp.trans ?_
      dsimp only [PostCore]; simp only [regsOwnAt_eq, tpidrOwnAt_eq]
      refine mt_sep_pure_intro_l trivial ?_
      exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))
    have hperm : ∀ A B C D F G H Er1 Er2 : MtIProp,
        iprop((A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ H) ∗ (Er1 ∗ Er2)) ⊢
          iprop(A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ Er1 ∗ (H ∗ Er2) ∗ emp) := fun A B C D F G H Er1 Er2 => by
      have h1 : iprop((A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ H) ∗ (Er1 ∗ Er2)) ⊢
          iprop(A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ (H ∗ (Er1 ∗ Er2))) := by
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        exact Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))))))
      refine (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)).trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr
    refine (hperm _ _ _ _ _ _ _ _ _).trans ?_
    simp only [regsOwnAt_eq, tpidrOwnAt_eq] at hchild_lift hparent_cont ⊢
    exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hchild_lift hparent_cont)))))))
  refine hpre.trans ((Iris.BI.sep_mono hcore .rfl).trans (wpOneStepModeStop_frame_r.trans ?_))
  refine wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_
  cases tn with
  | done => exact Iris.BI.sep_elim_left.trans (Iris.BI.pure_elim' False.elim)
  | runnable pc' => exact Iris.BI.sep_comm.mp
  | blocked _ _ => exact Iris.BI.sep_elim_left.trans (Iris.BI.pure_elim' False.elim)

/-- Subsequent-thread-spawn `SYS_clone` (`220`) in `wpOneStep`, using persistent `multiThreaded`
    (delegating directly to `MtWpUnified.wpOneStepModeStop_clone_next_excl`). -/
theorem wpOneStep_clone_next {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    {sas : SigAltStack} {sm : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          (∀ childTid : Tid,
            ⌜childTid ≠ tid ∧ 2 < childTid⌝ -∗
            (multiThreaded ∗
             ownMtFrag (atTid childTid (fragRegs childRb)) ∗
             ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
            mtWp onExit childTid ⊤ (pc + 4#64))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              ((∃ retTid : Tid,
                  ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                  multiThreaded ∗
                  ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }))) ∨
               (∃ err : BitVec 64,
                  ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                  multiThreaded ∗
                  ownMtFrag (atTid tid (fragRegs { rb with x0 := err })))))) := by
  intro childRb childTp
  rw [wpOneStep_eq, wpOneStepMt_eq]
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hdup : erasedTrace (Extra := DefaultExtra) ⊢ iprop(erasedTrace ∗ erasedTrace) :=
    Iris.BI.persistent_sep_dup_mp
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdup) .rfl).trans ?_
  let childWp := wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit))
  let PostCore : ThreadNextU → MtIProp := fun tn => match tn with
    | .runnable pc' => iprop(⌜some pc' = some (pc + 4#64)⌝ ∗
        ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
        ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
        ownMtFrag (atTid tid (fragSigMask sm)) ∗
        ((∃ retTid : Tid,
            ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗
            ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }))) ∨
         (∃ err : BitVec 64,
            ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
            multiThreaded ∗
            ownMtFrag (atTid tid (fragRegs { rb with x0 := err })))))
    | _ => iprop(⌜False⌝)
  have hcore := wpOneStepModeStop_clone_next_excl (Extra := DefaultExtra) (m := .div)
    (prog := Program.pureMem) (stop := termStop (exitedOnly onExit))
    (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    (P_tc := erasedTrace) (Q_tc := erasedTrace) (childWp := childWp) (Post := PostCore)
    rfl halign hnr hflags hsupp hnoPtid hnoClrCtid
    (fun os ms ms' _ => traceChanStep_erased (mtStepEffects Program.pureMem ms os ms'))
  have hpre :
      iprop(((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              multiThreaded ∗
              (∀ childTid : Tid,
                ⌜childTid ≠ tid ∧ 2 < childTid⌝ -∗
                (multiThreaded ∗
                 ownMtFrag (atTid childTid (fragRegs childRb)) ∗
                 ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
                 ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                 ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                 ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
                mtWp onExit childTid ⊤ (pc + 4#64))) ∗
             (erasedTrace ∗ erasedTrace)) ∗
            (∃ r : ExclRes, exclMonAt tid r)) ⊢
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               tpidrOwnAt tid dq tp ∗
               ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
               ownMtFrag (atTid tid (fragSigMask sm)) ∗
               multiThreaded ∗
               erasedTrace ∗
               (∀ childTid : Tid,
                 ⌜childTid ≠ tid ∧ 2 < childTid⌝ -∗
                 (multiThreaded ∗
                  regsOwnAt childTid childRb ∗
                  tpidrOwnAt childTid .discard childTp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
                  exclMonAt childTid none) -∗ childWp childTid ⊤ (pc + 4#64)) ∗
               ((tpidrOwnAt tid dq tp ∗
                 ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗
                 erasedTrace ∗
                 ((∃ retTid : Tid,
                     ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                     multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
                  (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                     multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
                PostCore (.runnable (pc + 4#64)))) ∗
              (∃ r : ExclRes, exclMonAt tid r)) := by
    refine Iris.BI.sep_mono ?_ .rfl
    have hchild_lift :
        iprop((∀ childTid : Tid,
                ⌜childTid ≠ tid ∧ 2 < childTid⌝ -∗
                (multiThreaded ∗
                 ownMtFrag (atTid childTid (fragRegs childRb)) ∗
                 ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
                 ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                 ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                 ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
                mtWp onExit childTid ⊤ (pc + 4#64)) ∗ erasedTrace) ⊢
          iprop(∀ childTid : Tid,
                 ⌜childTid ≠ tid ∧ 2 < childTid⌝ -∗
                 (multiThreaded ∗
                  regsOwnAt childTid childRb ∗
                  tpidrOwnAt childTid .discard childTp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
                  exclMonAt childTid none) -∗ childWp childTid ⊤ (pc + 4#64)) := by
      refine Iris.BI.forall_intro fun childTid => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.forall_elim childTid) .rfl) .rfl) .rfl).trans ?_
      refine (Iris.BI.sep_mono swap3 .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans ?_
      have hsplit :
          Iris.BI.BIBase.Entails (PROP := MtIProp)
            iprop(multiThreaded ∗ regsOwnAt childTid childRb ∗ tpidrOwnAt childTid .discard childTp ∗
                  ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                  ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none)
            iprop((multiThreaded ∗ ownMtFrag (atTid childTid (fragRegs childRb)) ∗
                   ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
                   ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                   ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                   ownMtFrag (atTid childTid (fragSigPending 0#64))) ∗ exclMonAt childTid none) := by
        simp only [regsOwnAt_eq, tpidrOwnAt_eq]
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)).trans ?_
        exact (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono .rfl hsplit).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (swap3.trans (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)) .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (mtWp_to_wpStop (r := none))
    have hparent_cont :
        (iprop(emp) : MtIProp) ⊢
          iprop((tpidrOwnAt tid dq tp ∗
                 ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗
                 erasedTrace ∗
                 ((∃ retTid : Tid,
                     ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                     multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
                  (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                     multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
                PostCore (.runnable (pc + 4#64))) := by
      apply Iris.BI.wand_intro
      refine Iris.BI.emp_sep.mp.trans ?_
      dsimp only [PostCore]; simp only [regsOwnAt_eq, tpidrOwnAt_eq]
      refine mt_sep_pure_intro_l trivial ?_
      exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))
    have hperm : ∀ A B C D F G H Er1 Er2 : MtIProp,
        iprop((A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ H) ∗ (Er1 ∗ Er2)) ⊢
          iprop(A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ Er1 ∗ (H ∗ Er2) ∗ emp) := fun A B C D F G H Er1 Er2 => by
      have h1 : iprop((A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ H) ∗ (Er1 ∗ Er2)) ⊢
          iprop(A ∗ B ∗ C ∗ D ∗ F ∗ G ∗ (H ∗ (Er1 ∗ Er2))) := by
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        exact Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))))))
      refine (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)).trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr
    refine (hperm _ _ _ _ _ _ _ _ _).trans ?_
    simp only [regsOwnAt_eq, tpidrOwnAt_eq] at hchild_lift hparent_cont ⊢
    exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hchild_lift hparent_cont)))))))
  refine hpre.trans ((Iris.BI.sep_mono hcore .rfl).trans (wpOneStepModeStop_frame_r.trans ?_))
  refine wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_
  cases tn with
  | done => exact Iris.BI.sep_elim_left.trans (Iris.BI.pure_elim' False.elim)
  | runnable pc' => exact Iris.BI.sep_comm.mp
  | blocked _ _ => exact Iris.BI.sep_elim_left.trans (Iris.BI.pure_elim' False.elim)

/-- Unified `SYS_clone` (`220`) in `wpOneStep` accepting either `singleThread (.own 1)` (first
    spawn) or persistent `multiThreaded` (subsequent spawns) via `singleThread (.own 1) ∨ multiThreaded`. -/
theorem wpOneStep_clone {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    {sas : SigAltStack} {sm : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          (∀ childTid : Tid,
            ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             ownMtFrag (atTid childTid (fragRegs childRb)) ∗
             ownMtFrag (atTid childTid (fragTpidr .discard childTp)) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗
            mtWp onExit childTid ⊤ (pc + 4#64))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragTpidr dq tp)) ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              ((∃ retTid : Tid,
                  ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                  multiThreaded ∗
                  ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }))) ∨
               (∃ err : BitVec 64,
                  ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                  (singleThread (.own 1) ∨ multiThreaded) ∗
                  ownMtFrag (atTid tid (fragRegs { rb with x0 := err })))))) := by
  intro childRb childTp
  -- Distribute `(singleThread (.own 1) ∨ multiThreaded)` outward and split into first vs next spawn
  have hdist : ∀ A B C D F G1 G2 H : MtIProp,
      iprop(A ∗ B ∗ C ∗ D ∗ F ∗ (G1 ∨ G2) ∗ H) ⊢
        iprop((A ∗ B ∗ C ∗ D ∗ F ∗ G1 ∗ H) ∨ (A ∗ B ∗ C ∗ D ∗ F ∗ G2 ∗ H)) := fun A B C D F G1 G2 H => by
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_or_right.mp))))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl Iris.BI.sep_or_left.mp)))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_or_left.mp))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_or_left.mp)).trans ?_
    exact (Iris.BI.sep_mono .rfl Iris.BI.sep_or_left.mp).trans Iris.BI.sep_or_left.mp
  refine (hdist _ _ _ _ _ _ _ _).trans (Iris.BI.or_elim ?_ ?_)
  · refine (wpOneStep_clone_first halign hnr hflags hsupp hnoPtid hnoClrCtid).trans
      (wpOneStep_mono fun opc => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.or_mono .rfl ?_)))))
    exact Iris.BI.exists_mono fun err => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.or_intro_l .rfl)
  · refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)))))).trans
      ((wpOneStep_clone_next halign hnr hflags hsupp hnoPtid hnoClrCtid).trans
        (wpOneStep_mono fun opc => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.or_mono .rfl ?_))))))
    · exact Iris.BI.forall_mono fun c => Iris.BI.wand_mono (Iris.BI.pure_mono fun ⟨h1, h2⟩ =>
        ⟨h1, Nat.le_of_lt h2⟩) .rfl
    · exact Iris.BI.exists_mono fun err => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.or_intro_r .rfl)

/-! ## 3. Multi-Threaded LL/SC Exclusive Store (`STXR*` / `STLXR*`) with Step-Indexed Fuel -/

/-- Step-indexed LL/SC failure fuel `▷^k ⌜False⌝` in `.conc` mode (`laterFalse 0 = ⌜False⌝`,
    `laterFalse (k + 1) = ▷ laterFalse k`). -/
def laterFalse : Nat → MtIProp
  | 0 => iprop(⌜False⌝)
  | k + 1 => iprop(▷ laterFalse k)

theorem laterFalse_zero : laterFalse 0 = (iprop(⌜False⌝) : MtIProp) := by
  simp [laterFalse]

theorem laterFalse_succ (k : Nat) : laterFalse (k + 1) = iprop(▷ laterFalse k) := by
  simp [laterFalse]

private theorem state_writeReg32_status (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).status = s.status := by cases r <;> rfl
private theorem state_writeReg32_pc (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).pc = s.pc := by cases r <;> rfl
private theorem state_writeReg32_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).mem = s.mem := by cases r <;> rfl
private theorem state_writeReg32_tpidr (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).tpidrEl0 = s.tpidrEl0 := by cases r <;> rfl
private theorem state_writeReg32_os (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).os = s.os := by cases r <;> rfl
private theorem state_writeReg32_excl (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).exclFails = s.exclFails := by cases r <;> rfl
private theorem state_writeReg32_icache (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).icache = s.icache := by cases r <;> rfl

private theorem machineRelProp_update_regs_excl_le {s s' : State} {rb rb' : MachineRegs}
    {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem) (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hos : s'.os = s.os)
    (hexcl : s'.exclFails.length ≤ s.exclFails.length)
    (hicache : s'.icache = s.icache)
    (hrel : MachineRelProp s (fragRegs rb • bf)) :
    MachineRelProp s' (fragRegs rb' • bf) := by
  rw [machineRelProp_iff_linux] at hrel ⊢
  rcases hrel with ⟨hr, htp, hex, hic, hlin⟩
  have hbf_none : bf.regs = none := (exclOptRel_op_some_frame_none hr).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel (fun r => MachineRegs.ofState s' = r)
      (some (Iris.Excl.excl (DiscreteVal.mk rb')) • bf.regs)
    rw [hbf_none]; exact hrb'
  · rw [htpidr]; exact htp
  · intro k hk; exact Nat.le_trans hexcl (hex k hk)
  · rcases hic with ⟨hc, hrx⟩
    refine ⟨fun a ag ha => ?_, fun a r hr => ?_⟩
    · simpa [arm64LinuxCpuView, hicache] using hc a ag ha
    · simpa [arm64LinuxCpuView, hmem, hicache] using hrx a r hr
  · rw [hmem, hos]; exact hlin

private theorem mtSigStateInv_applyThreadSingle_sameOs {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hsig : MtSigStateInv ms) (hts : ms.threads tid = some ts)
    (hos : s'.os = (ms.toThreadSingle ts).os) :
    MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  have hrlim : s'.os.rlimits = ms.shared.rlimits := congrArg LinuxOsState.rlimits hos
  have hsp : s'.os.sigPending = ts.sigPending := congrArg LinuxOsState.sigPending hos
  have hsm : s'.os.sigMask = ts.sigMask := congrArg LinuxOsState.sigMask hos
  refine ⟨by change s'.os.rlimits = {}; rw [hrlim]; exact hsig.1, fun t ts0 ht0 => ?_⟩
  by_cases h : t = tid
  · subst h
    rw [GhostMtState.threads_applyThreadSingle_self] at ht0; cases ht0
    exact ⟨by simpa [hsp, hsm] using (hsig.2 t ts hts).1,
      by simpa [hsp] using (hsig.2 t ts hts).2⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers h] at ht0
    cases invOthers with
    | false => exact hsig.2 t ts0 ht0
    | true =>
      simp only [↓reduceIte, Option.map_eq_some_iff] at ht0
      rcases ht0 with ⟨ts1, ht1, rfl⟩
      exact hsig.2 t ts1 ht1

private theorem machineRelProp_update_regsRaw_to_regs_excl_le {s s' : State} {rb rb' : MachineRegs}
    {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem) (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hos : s'.os = s.os)
    (hexcl : s'.exclFails.length ≤ s.exclFails.length)
    (hicache : s'.icache = s.icache)
    (hrel : MachineRelProp s (fragRegsRaw rb • bf)) :
    MachineRelProp s' (fragRegs rb' • bf) := by
  rw [machineRelProp_iff_linux] at hrel ⊢
  rcases hrel with ⟨hr, htp, hex, hic, hlin⟩
  have hbf_none : bf.regs = none := (exclOptRel_op_some_frame_none hr).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel (fun r => MachineRegs.ofState s' = r)
      (some (Iris.Excl.excl (DiscreteVal.mk rb')) • bf.regs)
    rw [hbf_none]; exact hrb'
  · rw [htpidr]; exact htp
  · intro k hk; exact Nat.le_trans hexcl (hex k hk)
  · rcases hic with ⟨hc, hrx⟩
    refine ⟨fun a ag ha => ?_, fun a r hr => ?_⟩
    · simpa [arm64LinuxCpuView, hicache] using hc a ag ha
    · simpa [arm64LinuxCpuView, hmem, hicache] using hrx a r hr
  · rw [hmem, hos]; exact hlin

private theorem ownMtStateAuth_frag_update_with_hw {Extra : Nat → Iris.GFunctor}
    {ms ms' : GhostMtState} {f f' : MtMachineFrag}
    (hva' : UserVaMapped ms'.shared.mem)
    (hsig' : MtSigStateInv ms')
    (hrel : ∀ f_frame : MtMachineFrag,
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (f • f_frame) →
      MtHwMonRel .conc ms (f • f_frame) →
      MtMachineRelProp ms' (f' • f_frame))
    (hnoOwn : MtTpidrDiscardOnly f → MtTpidrDiscardOnly f')
    (hdit : ∀ f_frame : MtMachineFrag,
      MtDitRel ms (f • f_frame) →
      MtDitRel ms' (f' • f_frame))
    (hmon : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f')
    (hfpcr' : MtFpcrInv ms → MtFpcrInv ms')
    (hmov' : MtMovprfxInv ms → MtMovprfxInv ms')
    (hhw' : ∀ f_frame : MtMachineFrag,
      MtHwMonRel .conc ms (f • f_frame) →
      MtHwMonRel .conc ms' (f' • f_frame)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢
      |==> iprop(ownMtStateAuth ms' ∗ ownMtFrag f') := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _, ← ownUCMRA_op 2 MachineGName _ _]
  refine ownUCMRA_update 2 MachineGName ?_
  refine Iris.View.auth_one_op_frag_update (R := MtMachineViewRel) fun _ bf hvr => ?_
  rcases hvr with ⟨hva, hsig, hmr, hconc, _, hfpcr, hmov, hhw⟩
  have ⟨hdisc0, hdit0, hmon0⟩ := hconc rfl
  have hmr' : MtMachineRelProp ms' (f' • bf) := hrel bf hva hsig hmr hhw
  exact ⟨hva', hsig', hmr', fun _ =>
    ⟨mtTpidrDiscardOnly_op (hnoOwn (mtTpidrDiscardOnly_mono_left hdisc0))
       (mtTpidrDiscardOnly_mono_right hdisc0),
     hdit bf hdit0,
     mtExclMonUnknownOnly_op_of_valid (hmon (mtExclMonUnknownOnly_mono_left hmon0))
       (mtExclMonUnknownOnly_mono_right hmon0) (mtMachineRelProp_valid hmr')⟩,
    (fun ht => nomatch ht),
    hfpcr' hfpcr,
    hmov' hmov,
    hhw' bf hhw⟩

/-- Forget a concurrent exact-or-cleared exclusive-monitor reservation `concExclMonAtFrag tid ea sz`
    back to wildcard `atTid tid (fragExclMon none)` at the start of any `wpOneStep` proof. -/
theorem wpOneStep_forget_concExclMonAt {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {sz : Nat} {Post : Option (BitVec 64) → MtIProp} :
    iprop(ownMtFrag (concExclMonAtFrag tid ea sz) ∗
          (ownMtFrag (atTid tid (fragExclMon none)) -∗ wpOneStep onExit tid E pc Post)) ⊢
      wpOneStep onExit tid E pc Post := by
  have heq : wpOneStep onExit tid E pc Post =
      wpOneStepMt onExit tid E pc (fun tn => match tn with
        | .done => Post none
        | .runnable pc' => Post (some pc')
        | .blocked _ _ => iprop(⌜False⌝)) := by rw [wpOneStep_eq]; rfl
  rw [heq]
  refine wpOneStepMt_bupd_state fun ms => ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine (Iris.BI.sep_mono (ownMtStateAuth_forget_concExclMonAt ms tid ea sz) .rfl).trans ?_
  refine Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)))

/-- Forget a concurrent exact-or-cleared exclusive-monitor reservation `concExclMonAtFrag tid ea sz`
    back to wildcard `atTid tid (fragExclMon none)` at the start of any `mtWp` proof. -/
theorem mtWp_forget_concExclMonAt {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {sz : Nat} :
    iprop(ownMtFrag (concExclMonAtFrag tid ea sz) ∗
          (ownMtFrag (atTid tid (fragExclMon none)) -∗ mtWp onExit tid E pc)) ⊢
      mtWp onExit tid E pc := by
  refine mtWp_bupd_state fun ms => ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine (Iris.BI.sep_mono (ownMtStateAuth_forget_concExclMonAt ms tid ea sz) .rfl).trans ?_
  refine Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)))

/-- Concurrent `LDXR*` / `LDAXR*` step on readable memory `fragPtsTo ea dq bs`: upgrades wildcard
    `fragRegs rb` to `fragRegsRaw rb'` plus a concurrent exact-or-cleared exclusive reservation
    `concExclMonAtFrag tid ea sz.bytes`, ruling out mismatched-`STXR` traps on a matching `STXR*`. -/
theorem wpOneStep_ldxr_mem_read_at {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure (.ldxr sz acq rn rt) s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.exclMon = some ⟨ea, sz.bytes⟩) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegsRaw rb')) ∗
              ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs)))) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.ldxr sz acq rn rt) ∧
         machineRegsOfThread ts = rb ∧
         ms.shared.mem.canRead ea bs.length = true ∧
         ms.shared.mem.readBytes ea bs.length = bs ∧
         (∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)⌝ := by
    rw [← ownMtFrag_op, ← ownMtFrag_op]
    refine (Iris.BI.sep_comm.mp.trans
      ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp)).trans
      (Iris.BI.pure_mono ?_)
    rintro ⟨⟨hva, hsig, hrel⟩, hmov⟩
    have hfetch := fetchState_of_mtRel hts hpc halign hdec hrel
    have hrest1 := mtMachineRelProp_mono_right hrel
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
    simp only [projectTid_op, projectTid_atTid] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hs1_pts : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [ORA.comm]; exact hs1
    obtain ⟨_, hcr, hrb_bytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hs1_pts
    exact ⟨hva, hsig, hmov, hfetch, hrb, hcr, hrb_bytes, hr8⟩
  refine (assert_pure_mt hagree).trans
    (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hfetch, hrb, hcr, hrb_bytes, hr8⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  let s := ms.toThreadSingle ts
  let s' := execInstPure (.ldxr sz acq rn rt) s
  have hexec_det : (execInst (.ldxr sz acq rn rt) s).Rel s' := by
    rw [execInst_eq_det hnomp rfl]; rfl
  have hnsvc : (Instr.ldxr sz acq rn rt) ≠ .system false 0#16 := fun h => nomatch h
  have hstep1 : MtStep Program.pureMem ms.ms os (applyThreadExec ms.ms os ts (.ldxr sz acq rn rt) s') :=
    MtStep.exec hge hts_raw hrun hawake hfetch hnsvc hexec_det
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hms'_eq : ms'_raw = applyThreadExec ms.ms os ts (.ldxr sz acq rn rt) s' := by
    cases hmt with
    | exec _ hts' _ _ hfet _ hex =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      rw [execInst_eq_det hnomp rfl] at hex
      subst hex; rfl
    | exec_svc _ hts' _ _ hfet _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  subst hms'_eq
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  obtain ⟨hrun', hpc', hrb', hmem', htp', hbrks', hbrk', hphys', hfs', htrace',
    hsa', hsas', hsm', hsp', hexcl', hmon'⟩ := heval s hrun hpc hrb hva hcr hrb_bytes hr8
  have hms1_eq : applyThreadExec ms.ms os ts (.ldxr sz acq rn rt) s' =
      ms.ms.applyThreadSingle os ts s' (some ⟨ea, sz.bytes⟩) false := by
    unfold applyThreadExec; dsimp only [instrMayWriteMem]; rw [hmon']
  rw [hms1_eq]
  let ms1 := ms.applyThreadSingle tid ts s' (some ⟨ea, sz.bytes⟩) false
  have hms1_raw : ms1.ms = ms.ms.applyThreadSingle os ts s' (some ⟨ea, sz.bytes⟩) false := by
    simp [ms1, GhostMtState.applyThreadSingle, hos_eq]
  let ts1 : ThreadState :=
    { regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
      tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
      dit := s'.dit, exclFails := s'.exclFails,
      sve := s'.sve, exclMon := some ⟨ea, sz.bytes⟩, status := s'.status,
      sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
      clearChildTid := ts.clearChildTid, futexWait := none,
      sigTrampolineDepth := ts.sigTrampolineDepth }
  have hts1 : ms1.threads tid = some ts1 :=
    GhostMtState.threads_applyThreadSingle_self ms tid ts s' (some ⟨ea, sz.bytes⟩) false
  have hs1_eq : ms1.toThreadSingle ts1 = s' := by
    have h0 : ∀ st : State,
        (ms.applyThreadSingle tid ts st (some ⟨ea, sz.bytes⟩) false).toThreadSingle
          { regs := st.regs, vregs := st.vregs, sp := st.sp, pc := st.pc, pstate := st.pstate,
            tpidrEl0 := st.tpidrEl0, fpsr := st.fpsr, fpcr := st.fpcr, tbi0 := st.tbi0,
            dit := st.dit, exclFails := st.exclFails,
            sve := st.sve, exclMon := some ⟨ea, sz.bytes⟩, status := st.status,
            sigAltStack := st.os.sigAltStack, sigMask := st.os.sigMask, sigPending := st.os.sigPending,
            clearChildTid := ts.clearChildTid, futexWait := none,
            sigTrampolineDepth := ts.sigTrampolineDepth } =
          { st with exclMon := some ⟨ea, sz.bytes⟩ } := fun st => by
      cases st with
      | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ os => cases os; rfl
    rw [show ms1.toThreadSingle ts1 = { s' with exclMon := some ⟨ea, sz.bytes⟩ } from h0 s', ← hmon']
  have hva' : UserVaMapped ms1.shared.mem := by
    change UserVaMapped s'.mem; rw [hmem']; exact hva
  have hsig_s' : SigStateInvCore s'.os :=
    execInstPure_sigStateInv (.ldxr sz acq rn rt) hrun' ⟨(hsig.2 tid ts hts).1, (hsig.2 tid ts hts).2, hsig.1⟩
  have hsig' : MtSigStateInv ms1 := by
    refine ⟨hsig_s'.2.2, fun t ts0 ht0 => ?_⟩
    by_cases ht : t = tid
    · subst ht
      rw [hts1] at ht0; cases ht0
      exact ⟨hsig_s'.1, hsig_s'.2.1⟩
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at ht0
      simp only [Bool.false_eq_true, ↓reduceIte] at ht0
      exact hsig.2 t ts0 ht0
  have hdit' : s'.dit = ts.dit := execInstPure_dit_of_not_ditWrite (by rw [isDitWriteInstr_eq]) s
  let fPre : MtMachineFrag := atTid tid (fragRegs rb • fragPtsTo ea dq bs)
  let fPost : MtMachineFrag :=
    (atTid tid (fragRegsRaw rb') • concExclMonAtFrag tid ea sz.bytes) • atTid tid (fragPtsTo ea dq bs)
  have hupd := ownMtStateAuth_frag_update_with_hw (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
    (f := fPre) (f' := fPost) hva' hsig'
    (fun f_frame _ _ hrel hhw => by
      have hprev := mtMachineRelProp_mono_right hrel
      have hprev_split := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hprev
      have hpre_split := (mtMachineRelProp_threadSingle_iff hts (fPre • f_frame)).mp hrel
      have hs_rel : MachineRelProp s
          ((fragRegs rb • fragPtsTo ea dq bs) • projectTid tid f_frame) := by
        simpa [fPre, projectTid_op, projectTid_atTid] using hpre_split.2.1
      have hs_rel' : MachineRelProp s'
          ((fragRegs rb' • fragPtsTo ea dq bs) • projectTid tid f_frame) := by
        rw [← ORA.assoc] at hs_rel ⊢
        exact machineRelProp_update_regs hrb' hmem' htp' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hs_rel hsm' hsp' (execInstPure_icache_rank_mono _ s)
          (congrArg LinuxOsState.isStackByte (execInstPure_os_eq _ s))
      have hbf_excl : (f_frame.threads tid).exclMonAddr = none := by
        have hu := hhw.1.1 tid
        simp only [MtMachineFrag.op_threads, fPre, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
          ThreadCpuFrag.op_exclMonAddr, fragRegs, fragRegsCore, fragPtsTo] at hu
        cases hbe : (f_frame.threads tid).exclMonAddr with
        | none => rfl
        | some _ => rw [hbe] at hu; exact False.elim hu
      have hbf_conc : (f_frame.threads tid).concExclMonAddr = none := by
        have hdisj := mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (tid := tid) (by
          simp only [MtMachineFrag.op_threads, fPre, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, fragRegs, fragRegsCore, fragPtsTo, hbf_excl]; rfl)
        simp only [MtMachineFrag.op_threads, fPre, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
          ThreadCpuFrag.op_concExclMonAddr] at hdisj
        exact hdisj
      have hbf_mon : (f_frame.threads tid).exclMon = none := by
        have hm := hpre_split.2.2.2.2.1
        simp only [MtMachineFrag.op_threads, fPre, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
          ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore, fragPtsTo] at hm
        cases hbm : (f_frame.threads tid).exclMon with
        | none => rfl
        | some _ => rw [hbm] at hm; exact False.elim hm
      rw [mtMachineRelProp_threadSingle_iff hts1, hs1_eq]
      refine ⟨?_, ?_, fun t hne_t hne_f => ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · change ORA.op (ORA.op (ORA.op none none) none) f_frame.linux.os.sigAltStack = none
          rw [hprev_split.1.1]; rfl
        · change ORA.op (ORA.op (ORA.op none none) none) f_frame.linux.os.sigMask = none
          rw [hprev_split.1.2.1]; rfl
        · change ORA.op (ORA.op (ORA.op none none) none) f_frame.linux.os.sigPending = none
          rw [hprev_split.1.2.2]; rfl
      · let em : MachineFrag := { ({} : MachineFrag) with exclMon := some (.excl ⟨none⟩) }
        have hproj_post : projectTid tid (fPost • f_frame) =
            ((fragRegsRaw rb' • em) • fragPtsTo ea dq bs) • projectTid tid f_frame := by
          simp only [fPost, em, projectTid_op, projectTid_atTid, projectTid_concExclMonAtFrag]
        rw [hproj_post]
        have hmr_eq : MachineRelProp s' (((fragRegsRaw rb' • em) • fragPtsTo ea dq bs) • projectTid tid f_frame) ↔
            MachineRelProp s' ((fragRegs rb' • fragPtsTo ea dq bs) • projectTid tid f_frame) := by
          simp only [machineRelProp_iff_linux]; rfl
        exact hmr_eq.mpr hs_rel'
      · have htf_eq : (fPost • f_frame).threads t = f_frame.threads t := by
          simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag,
            beq_eq_false_iff_ne.mpr hne_t, Bool.false_eq_true, ↓reduceIte]
          have hu : ({} : ThreadCpuFrag) = UORA.unit := rfl
          rw [hu, UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id]
        rw [htf_eq] at hne_f ⊢
        obtain ⟨ts_o, hts_o, htr_o⟩ := hprev_split.2.2.1 t hne_t hne_f
        exact ⟨ts_o, by rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hne_t]; exact hts_o, htr_o⟩
      · simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
          toThreadCpu, ThreadCpuFrag.op_dit]
        exact hprev_split.2.2.2.1
      · simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
          toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegsRaw, fragRegsRawCore, fragPtsTo, hbf_mon]
        trivial
      · refine ⟨?_, hprev_split.2.2.2.2.2.1.2.1, hprev_split.2.2.2.2.2.1.2.2⟩
        simp only [projectTid, MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, BEq.rfl,
          ↓reduceIte, toThreadCpu, ThreadCpuFrag.op_exclMonAddr, fragRegsRaw, fragRegsRawCore,
          fragPtsTo, hbf_excl]
        trivial
      · simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
          toThreadCpu, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]
        trivial)
    (fun _ t => by
      simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, toThreadCpu,
        ThreadCpuFrag.op_tpidr, fragRegsRaw, fragRegsRawCore, fragPtsTo]
      split <;> trivial)
    (fun _ => mtDitRel_of_noDit_swap
      (fun t => by dsimp only [fPre, atTid]; split <;> rfl)
      (fun t => by
        simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, ThreadCpuFrag.op_dit]
        split <;> rfl)
      fun t ts0 ht0 => by
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨ts1, hts1, hdit'⟩
        · exact ⟨ts0, by rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ h]; exact ht0, rfl⟩)
    (fun _ t => by
      simp only [MtMachineFrag.op_threads, fPost, atTid, concExclMonAtFrag, toThreadCpu,
        ThreadCpuFrag.op_exclMon, fragRegsRaw, fragRegsRawCore, fragPtsTo]
      split <;> trivial)
    (fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr (execInstPure_fpcr_eq _ fun _ h => nomatch h))
    (fun hmov_in => mtMovprfxInv_applyThreadSingle hts hmov_in (execInstPure_pendingMovprfx_none _ hnomp rfl))
    (fun _ hhw => mtHwMonRel_conc_set_concExclMonAt (f := fPre) (f' := fPost)
      (hcpu := execInstPure_cpu _ s)
      (by simp only [fPre, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, MachineFrag.op_hwMon,
            HwMonFrag.op_exclMonAddr, fragRegs, fragRegsCore, fragPtsTo]; rfl)
      (by simp only [fPost, MtMachineFrag.op_threads, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
            toThreadCpu, ThreadCpuFrag.op_exclMonAddr, fragRegsRaw, fragRegsRawCore, fragPtsTo]; rfl)
      (by simp only [fPost, MtMachineFrag.op_threads, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
            toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]; rfl)
      (fun t ht => by
        simp only [fPre, fPost, MtMachineFrag.op_threads, atTid, concExclMonAtFrag,
          beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMonAddr]; rfl)
      (fun t ht => by
        simp only [fPre, fPost, MtMachineFrag.op_threads, atTid, concExclMonAtFrag,
          beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_concExclMonAddr]; rfl)
      rfl rfl (execInstPure_zvaGranule _ s) (execInstPure_cacheLine _ s) hhw)
  have hdrop :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ∗ ownMtStateAuth ms) : MtIProp) ⊢
        iprop(ownMtStateAuth ms ∗ ownMtFrag fPre) := by
    dsimp only [fPre]; rw [atTid_op, ownMtFrag_op]
    exact (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans Iris.BI.sep_comm.mp
  refine (hdrop.trans hupd).trans (Iris.BIUpdate.mono ?_)
  have hwf' : MtStateWf ms1 := mtStateWf_applyThreadSingle hwf hl hrun (fun _ => hrun')
  have hge1 : ms1.shared.groupExit = none := by
    unfold ms1 GhostMtState.shared GhostMtState.applyThreadSingle MtState.applyThreadSingle
    simp [s', hrun', hge]
  have hlive' : match ms1.shared.groupExit with
      | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
      | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
    rw [hge1]; exact ⟨tid, ts1, hts1, hrun'⟩
  have htnpc : threadNextPc ms1 tid = some nextPc :=
    threadNextPc_eq_some hge1 hts1 hrun' hpc'
  have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
      else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
    split
    · rfl
    · contradiction
  refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
    ⟨hms1_raw, ghostMtStepRel_applyThreadSingle ms tid ts s' (some ⟨ea, sz.bytes⟩) false,
     Or.inr (Or.inr ⟨ts, s', some ⟨ea, sz.bytes⟩, false, rfl, fun _ => hmem'⟩),
     noFutexChange_applyThreadSingle hts hawake⟩ ?_)
  rw [hite]
  dsimp only [fPost]
  rw [ownMtFrag_op, ownMtFrag_op]
  refine Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
  exact mt_sep_pure_intro_l htnpc Iris.BI.sep_assoc.mp

/-- Concurrent `STXR*`/`STLXR*` atomic step rule on initialized writable memory with a concurrent
    exact-or-cleared exclusive-monitor reservation `concExclMonAtFrag tid ea sz.bytes` and arbitrary
    step-indexed resource `▷ P_fail`:
    - On commit (`Ws = 0`), updates `fragPtsTo ea (.own 1) oldBs` to `newBs`, clears the exclusive
      reservation back to `fragRegs`, and returns `P_fail`.
    - On spurious failure (`Ws = 1`, including lost exclusive monitor or oracle failure), leaves
      `oldBs` intact, clears the exclusive reservation back to `fragRegs`, and strips one `▷` from
      `▷ P_fail`.

    Because `P_fail` is arbitrary, this directly powers both Löb spinloops (`P_fail := loopIH`)
    and finite step-indexed fuel (`P_fail := laterFalse k`). -/
theorem wpOneStep_stxr_ptsTo_with_fuel {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)}
    {P_fail : MtIProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
          ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
          ▷ P_fail) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
          ((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗
            P_fail) ∨
           (ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
            P_fail)))) := by
  refine wpOneStep_intro_running fun ms os ts hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hc := mtStateWf_coupled hwf
  have hts_raw : ms.ms.threads os = some ts := (hc.2.1 tid os ts hl hrun).2.2
  have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
             ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
             ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
             ▷ P_fail) ∗ ownMtStateAuth ms) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         (ts.exclMon = none ∨ ts.exclMon = some ⟨ea, sz.bytes⟩) ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.stxr sz rel rs rn rt) ∧
         machineRegsOfThread ts = rb ∧
         ms.shared.mem.canWrite ea sz.bytes = true⌝ := by
    have hdrop_pf :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
               ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
               ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
               ▷ P_fail) ∗ ownMtStateAuth ms) ⊢
          iprop(ownMtStateAuth ms ∗
                ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word)) •
                  (atTid tid (fragRegsRaw rb) •
                    (concExclMonAtFrag tid ea sz.bytes • atTid tid (fragPtsTo ea (.own 1) oldBs))))) := by
      rw [ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))) .rfl).trans ?_
      exact Iris.BI.sep_comm.mp
    have hdrop_conc :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
               ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
               ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
               ▷ P_fail) ∗ ownMtStateAuth ms) ⊢
          iprop(ownMtStateAuth ms ∗ ownMtFrag (concExclMonAtFrag tid ea sz.bytes)) := by
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)) .rfl).trans ?_
      exact Iris.BI.sep_comm.mp
    refine (Iris.BI.and_intro
      (hdrop_pf.trans (Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))))
      (hdrop_conc.trans (ownMtStateAuth_concExclMonAt_agree ms tid ea sz.bytes))).trans ?_
    refine (Iris.BI.and_mono Iris.BI.pure_and.mp .rfl).trans (Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono ?_))
    rintro ⟨⟨⟨hva, hsig, hrel⟩, hmov⟩, hmon_conc⟩
    have hmon_ts : ts.exclMon = none ∨ ts.exclMon = some ⟨ea, sz.bytes⟩ := hmon_conc ts hts
    have hfetch := fetchState_of_mtRel hts hpc halign hdec hrel
    have hrest1 := mtMachineRelProp_mono_right hrel
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
    simp only [projectTid_op, projectTid_atTid, projectTid_concExclMonAtFrag] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hlen64 : oldBs.length ≤ 2 ^ 64 := by
      rw [hlen_old]; cases sz <;> simp [MemWidth.bytes]
    let em : MachineFrag := { ({} : MachineFrag) with exclMon := some (.excl ⟨none⟩) }
    have hs1_pts : MachineRelProp (ms.toThreadSingle ts)
        (fragPtsTo ea (.own 1) oldBs • (fragRegsRaw rb • em)) := by
      have heq : fragRegsRaw rb • (em • fragPtsTo ea (.own 1) oldBs) =
          fragPtsTo ea (.own 1) oldBs • (fragRegsRaw rb • em) := by
        rw [ORA.assoc, ORA.comm]
      rw [← heq]; exact hs1
    obtain ⟨_, hcw0, _⟩ := ptsTo_full_cells_of_rel hlen64 hs1_pts
    have hcw : ms.shared.mem.canWrite ea sz.bytes = true := by rwa [← hlen_old]
    exact ⟨hva, hsig, hmov, hmon_ts, hfetch, hrb, hcw⟩
  refine (assert_pure_mt hagree).trans
    (mt_sep_pure_elim_l fun ⟨hva, hsig, hmov, hmon_conc, hfetch, hrb, hcw⟩ => ?_)
  have hnomp : ts.sve.pendingMovprfx = none := hmov tid ts hts
  let s := ms.toThreadSingle ts
  have hexec_det : (execInst (.stxr sz rel rs rn rt) s).Rel (execInstPure (.stxr sz rel rs rn rt) s) := by
    rw [execInst_eq_det hnomp rfl]; rfl
  have hnsvc : (Instr.stxr sz rel rs rn rt) ≠ .system false 0#16 := fun h => nomatch h
  have hstep1 : MtStep Program.pureMem ms.ms os (execThreadPure ms.ms os ts (.stxr sz rel rs rn rt)) :=
    MtStep.exec hge hts_raw hrun hawake hfetch hnsvc hexec_det
  refine mt_sep_pure_intro_l ⟨_, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mt_sep_pure_elim_l fun hmt => ?_)
  have hms'_eq : ms'_raw = execThreadPure ms.ms os ts (.stxr sz rel rs rn rt) := by
    cases hmt with
    | exec _ hts' _ _ hfet _ hex =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      rw [execInst_eq_det hnomp rfl] at hex
      subst hex; rfl
    | exec_svc _ hts' _ _ hfet _ _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_raw] at hts'; cases hts'; rw [hnomp] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_raw] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | futex_spurious_wake _ hts' _ hw =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | deliver_sig _ _ hts' _ _ _ hdeliv _ =>
      rw [hts_raw] at hts'; cases hts'
      rw [mtStateWf_isDeliverableSig_false hwf hsig hts] at hdeliv; cases hdeliv
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdep _ _ =>
      rw [hts_raw] at hts'; cases hts'
      have h0 := mtStateWf_sigTrampolineDepth hwf tid ts hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_raw] at hts'; cases hts'; rw [hawake] at hw; cases hw
  subst hms'_eq
  let fPre : MtMachineFrag :=
    (atTid tid (fragRegsRaw rb) • concExclMonAtFrag tid ea sz.bytes) • atTid tid (fragPtsTo ea (.own 1) oldBs)
  have hre :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
             ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
             ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
             ▷ P_fail) ∗ ownMtStateAuth ms) ⊢
        iprop(▷ ((ownMtStateAuth ms ∗ ownMtFrag fPre) ∗ P_fail)) := by
    dsimp only [fPre]; rw [ownMtFrag_op, ownMtFrag_op]
    have h1 :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
               ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
               ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
               ▷ P_fail) ∗ ownMtStateAuth ms) ⊢
          iprop((ownMtStateAuth ms ∗
                 ((ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
                   ownMtFrag (concExclMonAtFrag tid ea sz.bytes)) ∗
                  ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)))) ∗ ▷ P_fail) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
      have hsh : ∀ A B C D E' : MtIProp,
          iprop((A ∗ B ∗ C ∗ D) ∗ E') ⊢ iprop((E' ∗ ((A ∗ B) ∗ C)) ∗ D) := fun _ _ _ _ _ => by
        refine (Iris.BI.sep_mono (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_assoc.mpr) .rfl).trans ?_
        exact swap3.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
      exact hsh _ _ _ _ _
    exact h1.trans ((Iris.BI.sep_mono Iris.BI.later_intro .rfl).trans Iris.BI.later_sep.mpr)
  refine hre.trans (Iris.BI.later_mono ?_)
  have hrb_s : MachineRegs.ofState s = rb := hrb
  have hcw_s : s.mem.canWrite ea sz.bytes = true := hcw
  have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb_s, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb_s]
  have hsp_s : checkRegSPAligned s rn = true := by
    cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
    all_goals try rfl
    change (MachineRegs.ofState s).spAligned = true
    rw [hrb_s]; exact hsp
  have hlen64 : oldBs.length ≤ 2 ^ 64 := by
    rw [hlen_old]; cases sz <;> simp [MemWidth.bytes]
  have huntag_s : s.untagDataAddr ea = ea :=
    untagDataAddr_eq_of_canWrite s hva (by cases sz <;> decide) (by cases sz <;> decide) hcw_s
  have hfail_branch :
      ∀ (s' : State) (invOthers : Bool),
        s'.status = .Running →
        s'.pc = pc + 4#64 →
        MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 →
        s'.mem = s.mem →
        s'.tpidrEl0 = s.tpidrEl0 →
        s'.os = s.os →
        s'.exclFails.length ≤ s.exclFails.length →
        s'.icache = s.icache →
        s'.dit = ts.dit →
        s'.fpcr = ts.fpcr →
        s'.sve.pendingMovprfx = none →
        s'.zvaGranule = ms.shared.zvaGranule →
        s'.cacheLine = ms.shared.cacheLine →
        s'.cpu = ms.shared.cpu →
        iprop((ownMtStateAuth ms ∗ ownMtFrag fPre) ∗ P_fail) ⊢
          |==> (∃ ms' : GhostMtState,
                ⌜ms'.ms = ms.ms.applyThreadSingle os ts s' none invOthers ∧
                 GhostMtStepRel ms ms' tid ∧ ExclMonStepOk ms ms' tid ∧ NoFutexChange ms ms' tid⌝ ∗
                MtStateInterpNoPool onExit ms' ∗
                (⌜threadNextPc ms' tid = some (pc + 4#64)⌝ ∗
                 ((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
                   ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗ P_fail) ∨
                  (ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
                   ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗ P_fail))) ∗
                (if ms'.nextTid = ms.nextTid
                 then (iprop(emp) : MtIProp)
                 else threadCont (mtWp onExit) ms' ms.nextTid ⊤)) := by
    intro s' invOthers hrun' hpc' hrb' hmem' htp' hos' hexcl' hicache' hdit' hfpcr_s' hmov_s' hzva_s' hcl_s' hcpu_s'
    let ms1 := ms.applyThreadSingle tid ts s' none invOthers
    have hms1_raw : ms1.ms = ms.ms.applyThreadSingle os ts s' none invOthers := by
      simp [ms1, GhostMtState.applyThreadSingle, hos_eq]
    have hva' : UserVaMapped ms1.shared.mem := by
      change UserVaMapped s'.mem; rw [hmem']; exact hva
    have hsig' : MtSigStateInv ms1 := mtSigStateInv_applyThreadSingle_sameOs hsig hts hos'
    have hupd := ownMtStateAuth_frag_update_with_hw (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
      (f := fPre)
      (f' := atTid tid (fragRegs (rb.writeReg .W32 rs 1#64) • fragPtsTo ea (.own 1) oldBs))
      hva' hsig' (fun f_frame _ _ hrel hhw => by
        have hprev : MtMachineRelProp ms f_frame := mtMachineRelProp_mono_right hrel
        have hprev_split := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hprev
        have hpre_split := (mtMachineRelProp_threadSingle_iff hts (fPre • f_frame)).mp hrel
        have hs_rel : MachineRelProp s
            ((fragRegsRaw rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) := by
          have h1 := hpre_split.2.1
          simp only [fPre, projectTid_op, projectTid_atTid, projectTid_concExclMonAtFrag] at h1
          have hmr_eq : MachineRelProp s
              (((fragRegsRaw rb • { ({} : MachineFrag) with exclMon := some (.excl ⟨none⟩) }) •
                fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) ↔
              MachineRelProp s ((fragRegsRaw rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) := by
            simp only [machineRelProp_iff_linux]; rfl
          exact hmr_eq.mp h1
        have hs_rel' : MachineRelProp s'
            ((fragRegs (rb.writeReg .W32 rs 1#64) • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) := by
          rw [← ORA.assoc] at hs_rel ⊢
          exact machineRelProp_update_regsRaw_to_regs_excl_le hrb' hmem' htp' hos' hexcl' hicache' hs_rel
        have hbf_mon : (f_frame.threads tid).exclMon = none := by
          have hm := hpre_split.2.2.2.2.1
          simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
            toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegsRaw, fragRegsRawCore, fragPtsTo] at hm
          cases hbm : (f_frame.threads tid).exclMon with
          | none => rfl
          | some _ => rw [hbm] at hm; exact False.elim hm
        have hbf_conc : (f_frame.threads tid).concExclMonAddr = none := by
          have hv := hhw.1.2.2.1 tid
          simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
            toThreadCpu, ThreadCpuFrag.op_concExclMonAddr] at hv
          cases hbc : (f_frame.threads tid).concExclMonAddr with
          | none => rfl
          | some _ => rw [hbc] at hv; exact False.elim hv
        have hbf_excl : (f_frame.threads tid).exclMonAddr = none := by
          have hdisj := mtExclMonAddrConcDisjoint_excl_none_of_conc_some hhw.1.2.2.2 (tid := tid) (by
            simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
              toThreadCpu, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]; rfl)
          simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
            toThreadCpu, ThreadCpuFrag.op_exclMonAddr, fragRegsRaw, fragRegsRawCore, fragPtsTo] at hdisj
          exact hdisj
        exact mtMachineRelProp_applyThreadSingle hts hprev hs_rel'
          (by
            change ✓ ORA.op (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none) (f_frame.threads tid).exclMon
            rw [hbf_mon]; trivial)
          (⟨by
              change ✓ ORA.op (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none) (f_frame.threads tid).exclMonAddr
              rw [hbf_excl]; trivial,
            hprev_split.2.2.2.2.2.1.2.1, hprev_split.2.2.2.2.2.1.2.2⟩))
      (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
      (fun _ => mtDitRel_of_noDit_swap
        (fun t => by
          simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, ThreadCpuFrag.op_dit]
          split <;> rfl)
        (atTid_dit_none tid _)
        fun t ts0 ht0 => by
          by_cases h : t = tid
          · subst h; rw [hts] at ht0; cases ht0
            exact ⟨_, GhostMtState.threads_applyThreadSingle_self ms t ts s' none invOthers, hdit'⟩
          · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' none invOthers h]
            cases invOthers
            · exact ⟨ts0, ht0, rfl⟩
            · exact ⟨ThreadState.invalidateExclMonIfChanged ms.shared.mem s'.mem ts0, by simp [ht0], rfl⟩)
      (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr (by
        change ExclMonUnknownOnly (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none); trivial))
      (fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr_s')
      (fun hmov_in => mtMovprfxInv_applyThreadSingle hts hmov_in hmov_s')
      (fun _ hhw => mtHwMonRel_conc_clear_concExclMonAt (f := fPre)
        (f' := atTid tid (fragRegs (rb.writeReg .W32 rs 1#64) • fragPtsTo ea (.own 1) oldBs))
        (hcpu := hcpu_s')
        (by simp only [fPre, MtMachineFrag.op_threads, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
              toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]; rfl)
        (by simp only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu, MachineFrag.op_hwMon,
              HwMonFrag.op_exclMonAddr, fragRegs, fragRegsCore, fragPtsTo]; rfl)
        (by simp only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu])
        (fun t ht => by
          simp only [fPre, MtMachineFrag.op_threads, atTid, concExclMonAtFrag,
            beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMonAddr]; rfl)
        (fun t ht => by
          simp only [fPre, MtMachineFrag.op_threads, atTid, concExclMonAtFrag,
            beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_concExclMonAddr]; rfl)
        rfl rfl hzva_s' hcl_s' hhw)
    refine (Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
    have hwf' : MtStateWf ms1 := mtStateWf_applyThreadSingle hwf hl hrun (fun _ => hrun')
    have hge1 : ms1.shared.groupExit = none := by
      unfold ms1 GhostMtState.shared GhostMtState.applyThreadSingle MtState.applyThreadSingle
      simp [hrun', hge]
    have hts1 : ∃ ts1, ms1.threads tid = some ts1 ∧ ts1.status = .Running ∧ ts1.pc = pc + 4#64 :=
      ⟨_, GhostMtState.threads_applyThreadSingle_self ms tid ts s' none invOthers, hrun', hpc'⟩
    obtain ⟨ts1, hts1_eq, hts1_run, hts1_pc⟩ := hts1
    have hlive' : match ms1.shared.groupExit with
        | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
        | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
      rw [hge1]; exact ⟨tid, ts1, hts1_eq, hts1_run⟩
    have htnpc : threadNextPc ms1 tid = some (pc + 4#64) :=
      threadNextPc_eq_some hge1 hts1_eq hts1_run hts1_pc
    have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
        else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
      split
      · rfl
      · contradiction
    refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
      ⟨hms1_raw, ghostMtStepRel_applyThreadSingle ms tid ts s' none invOthers,
       Or.inr (Or.inr ⟨ts, s', none, invOthers, rfl, fun _ => hmem'⟩),
       noFutexChange_applyThreadSingle hts hawake⟩ ?_)
    rw [hite]
    rw [atTid_op, ownMtFrag_op]
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_)
    refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine mt_sep_pure_intro_l htnpc ?_
    exact Iris.BI.sep_assoc.mp.trans Iris.BI.or_intro_r
  unfold execThreadPure applyThreadExec
  dsimp only
  rcases hmon_conc with hmon_none | hmon_some
  · have hmon_s : s.exclMon = none := hmon_none
    have heval_eq :
        execInstPure (.stxr sz rel rs rn rt) s =
          ((s.clearExclMon).writeReg .W32 rs 1#64).advancePC := by
      dsimp only [execInstPure]
      simp only [hsp_s, hrn, huntag_s, hal, hcw_s, hmon_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let s' := execInstPure (.stxr sz rel rs rn rt) s
    have hs'_mon : s'.exclMon = none := by
      dsimp only [s']; rw [heval_eq]; cases rs <;> rfl
    rw [hs'_mon]
    refine hfail_branch s' ((s'.status == .Running) && ts.exclMon.isSome && !ts.exclFails.headD false)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 1#64)
      (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      (by dsimp only [s']; rw [heval_eq]; cases rs <;> exact hnomp)
      (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
    · dsimp only [s']; rw [heval_eq]
      show ((s.clearExclMon).writeReg .W32 rs 1#64).status = .Running
      rw [state_writeReg32_status]; exact hrun
    · dsimp only [s']; rw [heval_eq]
      show ((s.clearExclMon).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
      rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
    · dsimp only [s']
      rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      exact congrArg (fun r => r.writeReg .W32 rs 1#64) hrb_s
    · dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 1#64
    · dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 1#64
    · dsimp only [s']; rw [heval_eq]; exact state_writeReg32_os _ rs 1#64
    · have h1 : s'.exclFails = s.exclFails := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 1#64
      rw [h1]
  · have hmon_s : s.exclMon = some ⟨ea, sz.bytes⟩ := hmon_some
    cases hfail : s.exclWillFail with
    | false =>
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
        dsimp only [execInstPure]
        simp only [hsp_s, hrn, huntag_s, hal, hcw_s, hmon_s, hrt, hfail, bne_self_eq_false,
          Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwrite]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hs'_mon : s'.exclMon = none := by
        dsimp only [s']; rw [heval_eq]; cases rs <;> rfl
      rw [hs'_mon]
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
        exact congrArg (fun r => r.writeReg .W32 rs 0#64)
          ((MachineRegs.ofState_stepExclOracle s).trans hrb_s)
      have hmem' : s'.mem = s.mem.writeBytes ea newBs := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 0#64
      have htp' : s'.tpidrEl0 = s.tpidrEl0 := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 0#64
      have hos' : s'.os = s.os := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_os _ rs 0#64
      have hexcl' : s'.exclFails.length ≤ s.exclFails.length := by
        have h1 : s'.exclFails = s.exclFails.tail := by
          dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 0#64
        rw [h1, List.length_tail]; exact Nat.sub_le _ _
      let didWrite := (s'.status == .Running) && ts.exclMon.isSome && !ts.exclFails.headD false
      have hdw_true : didWrite = true := by
        have hxf : ts.exclFails.headD false = false := hfail
        dsimp only [didWrite]
        rw [hrun', hmon_some, hxf]
        rfl
      let ms1 := ms.applyThreadSingle tid ts s' none didWrite
      have hms1_raw : ms1.ms = ms.ms.applyThreadSingle os ts s' none didWrite := by
        simp [ms1, GhostMtState.applyThreadSingle, hos_eq]
      have hva' : UserVaMapped ms1.shared.mem := execInstPure_userVaMapped (.stxr sz rel rs rn rt) hva
      have hsig' : MtSigStateInv ms1 := mtSigStateInv_applyThreadSingle_sameOs hsig hts hos'
      have hupd := ownMtStateAuth_frag_update_with_hw (Extra := DefaultExtra) (ms := ms) (ms' := ms1)
        (f := fPre)
        (f' := atTid tid (fragRegs (rb.writeReg .W32 rs 0#64) • fragPtsTo ea (.own 1) newBs))
        hva' hsig' (fun f_frame _ _ hrel hhw => by
          have hprev : MtMachineRelProp ms f_frame := mtMachineRelProp_mono_right hrel
          have hprev_split := (mtMachineRelProp_threadSingle_iff hts f_frame).mp hprev
          have hpre_split := (mtMachineRelProp_threadSingle_iff hts (fPre • f_frame)).mp hrel
          have hs_rel : MachineRelProp s
              ((fragRegsRaw rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) := by
            have h1 := hpre_split.2.1
            simp only [fPre, projectTid_op, projectTid_atTid, projectTid_concExclMonAtFrag] at h1
            have hmr_eq : MachineRelProp s
                (((fragRegsRaw rb • { ({} : MachineFrag) with exclMon := some (.excl ⟨none⟩) }) •
                  fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) ↔
                MachineRelProp s ((fragRegsRaw rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid f_frame) := by
              simp only [machineRelProp_iff_linux]; rfl
            exact hmr_eq.mp h1
          have hs_rel_p : MachineRelProp s
              (fragPtsTo ea (.own 1) oldBs • (fragRegsRaw rb • projectTid tid f_frame)) := by
            rw [ORA.comm (x := fragRegsRaw rb), ← ORA.assoc] at hs_rel; exact hs_rel
          obtain ⟨_, _, hrel_u⟩ := ptsTo_full_cells_of_rel hlen64 hs_rel_p
          rw [hlen_old, ← hlen_new] at hrel_u
          have hstep_mem := machineRelProp_setMem_writeBytes_uninit hrel_u
          have hstep_mem' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegsRaw rb • (fragPtsTo ea (.own 1) newBs • projectTid tid f_frame)) := by
            rw [ORA.assoc, ORA.comm (x := fragPtsTo ea (.own 1) newBs), ← ORA.assoc] at hstep_mem
            exact hstep_mem
          have hs_rel' : MachineRelProp s'
              ((fragRegs (rb.writeReg .W32 rs 0#64) • fragPtsTo ea (.own 1) newBs) • projectTid tid f_frame) := by
            rw [← ORA.assoc]
            exact machineRelProp_update_regsRaw_to_regs_excl_le (s := s.setMem (s.mem.writeBytes ea newBs))
              hrb' hmem' htp' hos' hexcl'
              (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 0#64) hstep_mem'
          have hbf_mon : (f_frame.threads tid).exclMon = none := by
            have hm := hpre_split.2.2.2.2.1
            simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
              toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegsRaw, fragRegsRawCore, fragPtsTo] at hm
            cases hbm : (f_frame.threads tid).exclMon with
            | none => rfl
            | some _ => rw [hbm] at hm; exact False.elim hm
          have hbf_conc : (f_frame.threads tid).concExclMonAddr = none := by
            have hv := hhw.1.2.2.1 tid
            simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
              toThreadCpu, ThreadCpuFrag.op_concExclMonAddr] at hv
            cases hbc : (f_frame.threads tid).concExclMonAddr with
            | none => rfl
            | some _ => rw [hbc] at hv; exact False.elim hv
          have hbf_excl : (f_frame.threads tid).exclMonAddr = none := by
            have hdisj := mtExclMonAddrConcDisjoint_excl_none_of_conc_some hhw.1.2.2.2 (tid := tid) (by
              simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
                toThreadCpu, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]; rfl)
            simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
              toThreadCpu, ThreadCpuFrag.op_exclMonAddr, fragRegsRaw, fragRegsRawCore, fragPtsTo] at hdisj
            exact hdisj
          exact mtMachineRelProp_applyThreadSingle hts hprev hs_rel'
            (by
              change ✓ ORA.op (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none) (f_frame.threads tid).exclMon
              rw [hbf_mon]; trivial)
            (⟨by
                change ✓ ORA.op (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none) (f_frame.threads tid).exclMonAddr
                rw [hbf_excl]; trivial,
              hprev_split.2.2.2.2.2.1.2.1, hprev_split.2.2.2.2.2.1.2.2⟩))
        (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
        (fun _ => mtDitRel_of_noDit_swap
          (fun t => by
            simp only [MtMachineFrag.op_threads, fPre, atTid, concExclMonAtFrag, ThreadCpuFrag.op_dit]
            split <;> rfl)
          (atTid_dit_none tid _)
          fun t ts0 ht0 => by
            have hdit' : s'.dit = ts.dit := by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl
            by_cases h : t = tid
            · subst h; rw [hts] at ht0; cases ht0
              exact ⟨_, GhostMtState.threads_applyThreadSingle_self ms t ts s' none didWrite, hdit'⟩
            · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' none didWrite h]
              cases didWrite
              · exact ⟨ts0, ht0, rfl⟩
              · exact ⟨ThreadState.invalidateExclMonIfChanged ms.shared.mem s'.mem ts0, by simp [ht0], rfl⟩)
        (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr (by
          change ExclMonUnknownOnly (ORA.op (some (Iris.Excl.excl ⟨none⟩)) none); trivial))
        (fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr
          (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl))
        (fun hmov_in => mtMovprfxInv_applyThreadSingle hts hmov_in
          (by dsimp only [s']; rw [heval_eq]; cases rs <;> exact hnomp))
        (fun _ hhw => mtHwMonRel_conc_clear_concExclMonAt (f := fPre)
          (f' := atTid tid (fragRegs (rb.writeReg .W32 rs 0#64) • fragPtsTo ea (.own 1) newBs))
          (hcpu := execInstPure_cpu _ s)
          (by simp only [fPre, MtMachineFrag.op_threads, atTid, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
                toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]; rfl)
          (by simp only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu, MachineFrag.op_hwMon,
                HwMonFrag.op_exclMonAddr, fragRegs, fragRegsCore, fragPtsTo]; rfl)
          (by simp only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu])
          (fun t ht => by
            simp only [fPre, MtMachineFrag.op_threads, atTid, concExclMonAtFrag,
              beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_exclMonAddr]; rfl)
          (fun t ht => by
            simp only [fPre, MtMachineFrag.op_threads, atTid, concExclMonAtFrag,
              beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte, ThreadCpuFrag.op_concExclMonAddr]; rfl)
          rfl rfl
          (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
          (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl) hhw)
      refine (Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
      have hwf' : MtStateWf ms1 := mtStateWf_applyThreadSingle hwf hl hrun (fun _ => hrun')
      have hge1 : ms1.shared.groupExit = none := by
        unfold ms1 GhostMtState.shared GhostMtState.applyThreadSingle MtState.applyThreadSingle
        simp [hrun', hge]
      have hts1 : ∃ ts1, ms1.threads tid = some ts1 ∧ ts1.status = .Running ∧ ts1.pc = pc + 4#64 :=
        ⟨_, GhostMtState.threads_applyThreadSingle_self ms tid ts s' none didWrite, hrun', hpc'⟩
      obtain ⟨ts1, hts1_eq, hts1_run, hts1_pc⟩ := hts1
      have hlive' : match ms1.shared.groupExit with
          | none => ∃ t ts0, ms1.threads t = some ts0 ∧ ts0.status = .Running
          | some _ => ∃ out, AsmCore.Process.ProcessTerminatedOutcome arm64Machine ms1.ms out ∧ onExit out := by
        rw [hge1]; exact ⟨tid, ts1, hts1_eq, hts1_run⟩
      have htnpc : threadNextPc ms1 tid = some (pc + 4#64) :=
        threadNextPc_eq_some hge1 hts1_eq hts1_run hts1_pc
      have hite : (if ms1.nextTid = ms.nextTid then (iprop(emp) : MtIProp)
          else threadCont (mtWp onExit) ms1 ms.nextTid ⊤) = iprop(emp) := by
        split
        · rfl
        · contradiction
      refine Iris.BI.exists_intro_trans ms1 (mt_sep_pure_intro_l
        ⟨hms1_raw, ghostMtStepRel_applyThreadSingle ms tid ts s' none didWrite,
         Or.inr (Or.inr ⟨ts, s', none, didWrite, rfl, fun h => by rw [hdw_true] at h; cases h⟩),
         noFutexChange_applyThreadSingle hts hawake⟩ ?_)
      rw [hite]
      rw [atTid_op, ownMtFrag_op]
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono (mtStateInterpNoPool_intro hwf' hlive') ?_)
      refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      refine mt_sep_pure_intro_l htnpc ?_
      exact Iris.BI.sep_assoc.mp.trans Iris.BI.or_intro_l
    | true =>
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).advancePC := by
        dsimp only [execInstPure]
        simp only [hsp_s, hrn, huntag_s, hal, hcw_s, hmon_s, hfail, bne_self_eq_false,
          Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hs'_mon : s'.exclMon = none := by
        dsimp only [s']; rw [heval_eq]; cases rs <;> rfl
      rw [hs'_mon]
      refine hfail_branch s' ((s'.status == .Running) && ts.exclMon.isSome && !ts.exclFails.headD false)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> exact hnomp)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      · dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      · dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      · dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
        exact congrArg (fun r => r.writeReg .W32 rs 1#64)
          ((MachineRegs.ofState_stepExclOracle s).trans hrb_s)
      · dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 1#64
      · dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 1#64
      · dsimp only [s']; rw [heval_eq]; exact state_writeReg32_os _ rs 1#64
      · have h1 : s'.exclFails = s.exclFails.tail := by
          dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 1#64
        rw [h1, List.length_tail]; exact Nat.sub_le _ _

/-- Specialization of `wpOneStep_stxr_ptsTo_with_fuel` to step-indexed failure fuel `laterFalse k`
    (`▷^k ⌜False⌝`), matching the exact shape of `step_stxr_ptsTo_raw`:
    - On commit (`Ws = 0`), updates memory to `newBs`, clears `concExclMonAtFrag` to `fragRegs`,
      and preserves `laterFalse k`.
    - On spurious failure (`Ws = 1`), proves `0 < k`, preserves `oldBs`, clears `concExclMonAtFrag`
      to `fragRegs`, and decrements fuel to `laterFalse (k - 1)`. -/
theorem wpOneStep_stxr_ptsTo_laterFalse {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
          ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
          laterFalse k) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
          ((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗
            laterFalse k) ∨
           (⌜0 < k⌝ ∗
            ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
            laterFalse (k - 1))))) := by
  cases k with
  | zero =>
    change iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                 ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
                 ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
                 ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
                 ⌜False⌝) ⊢ _
    exact (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
      (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right))).trans
      (Iris.BI.pure_elim' fun hf => False.elim hf)
  | succ k' =>
    change iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                 ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
                 ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
                 ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
                 ▷ laterFalse k') ⊢ _
    refine (wpOneStep_stxr_ptsTo_with_fuel (P_fail := laterFalse k')
      halign hdec hea hsp hal hlen_old hlen_new hwrite).trans (wpOneStep_mono fun opc => ?_)
    refine Iris.BI.sep_mono .rfl (Iris.BI.or_elim ?_ ?_)
    · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.later_intro)).trans Iris.BI.or_intro_l
    · exact (mt_sep_pure_intro_l (Nat.zero_lt_succ k') .rfl).trans Iris.BI.or_intro_r

/-- CPS `mtWp` rule for `STXR*`/`STLXR*` on initialized writable memory with concurrent
    exact-or-cleared reservation `concExclMonAtFrag tid ea sz.bytes` and step-indexed failure
    fuel `laterFalse k` (`▷^k ⌜False⌝`). -/
theorem mtWp_step_stxr_ptsTo_with_fuel {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
          ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
          laterFalse k ∗
          ((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗
            laterFalse k) -∗ mtWp onExit tid E (pc + 4#64)) ∗
          (⌜0 < k⌝ -∗
            (ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
             ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
             laterFalse (k - 1)) -∗ mtWp onExit tid E (pc + 4#64))) ⊢
      mtWp onExit tid E pc := by
  let Pre := iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                   ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
                   ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
                   ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
                   laterFalse k)
  let KOk := iprop((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
                    ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗
                    laterFalse k) -∗ mtWp onExit tid E (pc + 4#64))
  let KFail := iprop(⌜0 < k⌝ -∗
                     (ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
                      ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
                      laterFalse (k - 1)) -∗ mtWp onExit tid E (pc + 4#64))
  have hgroup :
      iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
            ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
            laterFalse k ∗ KOk ∗ KFail) ⊢
        iprop(Pre ∗ (KOk ∗ KFail)) := by
    have ha : ∀ A B C D E' F : MtIProp, iprop(A ∗ B ∗ C ∗ D ∗ E' ∗ F) ⊢ iprop((A ∗ B ∗ C ∗ D ∗ E') ∗ F) :=
      fun A B C D E' F => by
        calc iprop(A ∗ B ∗ C ∗ D ∗ E' ∗ F)
            ⊢ iprop((A ∗ B) ∗ (C ∗ (D ∗ (E' ∗ F)))) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop(((A ∗ B) ∗ C) ∗ (D ∗ (E' ∗ F))) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((((A ∗ B) ∗ C) ∗ D) ∗ (E' ∗ F)) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop(((((A ∗ B) ∗ C) ∗ D) ∗ E') ∗ F) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((A ∗ (B ∗ (C ∗ (D ∗ E')))) ∗ F) :=
              Iris.BI.sep_mono
                (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_assoc.mp)) .rfl
    exact ha _ _ _ _ _ iprop(KOk ∗ KFail)
  refine hgroup.trans ?_
  refine (Iris.BI.sep_mono
    (wpOneStep_stxr_ptsTo_laterFalse (onExit := onExit) (E := E)
      halign hdec hea hsp hal hlen_old hlen_new hwrite) .rfl).trans ?_
  refine wpOneStep_frame_r.trans ((wpOneStep_mono fun opc => ?_).trans wpOneStep_to_wp)
  refine Iris.BI.sep_assoc.mp.trans (mt_sep_pure_elim_l fun hopc => ?_)
  subst hopc
  dsimp only
  refine Iris.BI.wand_elim (Iris.BI.or_elim (Iris.BI.wand_intro ?_) (Iris.BI.wand_intro ?_))
  · exact (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans
      (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))
  · refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (mt_sep_pure_elim_l fun hk => ?_)
    refine (Iris.BI.sep_mono .rfl
      ((mt_sep_pure_intro_r hk .rfl).trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)

end AtomSep.MtIris
