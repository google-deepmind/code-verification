/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Invariants
public import Iris.Algebra.OFE
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Higher-Order Step-Indexed Iris-x86-64 CPS Weakest Precondition (`ProofLib.X86.Concurrent.Wp`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Defines the step-indexed Iris-x86-64 multi-threaded sequentially-consistent (SC)
  weakest precondition polymorphic over user-extensible cameras `{Extra : ExtraGF}`:
  1. Well-formedness invariant `MtStateWf cpuPre ms` and multi-threaded spawn flag `mtIsMultiThreaded`.
  2. Futex waiter register pool (`blockedRegOfThread`, `blockedRegsPool`, `wokenRegOfThread`,
     `wokenRegsPool`) and post-step thread status (`ThreadNext`, `threadNext`, `wakeRegs`,
     `threadContOf`, `threadCont`) matching x86-64 `FUTEX_WAIT` / `FUTEX_WAKE` /
     `futex_spurious_wake` semantics (`rip` already post-`SYSCALL`, `RAX := 0`, `RCX`/`R11`
     havoced).
  3. State interpretation `MtStateInterpStop prog stop ms tr always cpuPre`.
  4. Single-step atomic WP (`wpOneStepStop`) minting `£ 1` later credit per runnable step,
     contractive step operator (`wpPreStop`), and guarded Banach fixpoint (`wpStop`).
  5. Core WP laws (`wpStop_unfold`, `wpStop_fupd`, `wpStop_mono_mask`, `wpStop_mono_stop`,
     `wpStop_frame_r`, `wpStop_loeb`, `wpStop_inv_open_lc`, `wpStop_bind_step`,
     `wpStop_step_run_lc`, `wpStop_step_exit`, `wpStop_step_groupExit`, `wpStop_step_block`,
     `wpStop_step_spawn`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AsmCore X86 X86.Process X86.World
open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA

/-! ## 0. Small BI & Mask Helpers -/

private theorem sep_pure_elim_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans
    (Iris.BI.pure_elim_left h)

private theorem sep_pure_intro_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra}
    (h : φ) (hPQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro h) hPQ)

private theorem swap3 {Extra : ExtraGF} {A B C : X86MtIPropFor Extra} :
    iprop((A ∗ B) ∗ C) ⊢ iprop((A ∗ C) ∗ B) :=
  Iris.BI.sep_assoc.mp.trans
    ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)

private theorem sep_or_distrib_l {Extra : ExtraGF} {A B C : X86MtIPropFor Extra} :
    iprop((A ∨ B) ∗ C) ⊢ iprop((A ∗ C) ∨ (B ∗ C)) :=
  (Iris.BI.sep_mono (Iris.BI.or_elim (Iris.BI.wand_intro Iris.BI.or_intro_l)
    (Iris.BI.wand_intro Iris.BI.or_intro_r)) .rfl).trans (Iris.BI.wand_elim .rfl)

private theorem sep_exists_pull_l {Extra : ExtraGF} {α : Type _} {P : α → X86MtIPropFor Extra}
    {Q : X86MtIPropFor Extra} :
    iprop((∃ x, P x) ∗ Q) ⊢ iprop(∃ x, P x ∗ Q) :=
  (Iris.BI.sep_mono (Iris.BI.exists_elim fun x =>
    Iris.BI.wand_intro (Iris.BI.exists_intro (Ψ := fun y => iprop(P y ∗ Q)) x)) .rfl).trans
    (Iris.BI.wand_elim .rfl)

private theorem exists_intro_trans {Extra : ExtraGF} {α : Type _} {P : X86MtIPropFor Extra}
    {Ψ : α → X86MtIPropFor Extra} (a : α) (h : P ⊢ Ψ a) : P ⊢ iprop(∃ x, Ψ x) :=
  h.trans (Iris.BI.exists_intro a)

private theorem sep_re4 {Extra : ExtraGF} {A B C D : X86MtIPropFor Extra} :
    iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
  Iris.BI.sep_assoc.mp.trans
    ((Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
      (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp))).trans
      Iris.BI.sep_assoc.mpr)

private theorem coPset_empty_subset (E : CoPset) : (∅ : CoPset) ⊆ E :=
  fun _ h => False.elim (CoPset.mem_empty h)

private theorem fupd_empty_mask_intro {Extra : ExtraGF} {E : CoPset}
    {P : X86MtIPropFor Extra} : P ⊢ iprop(|={E, ∅}=> P) :=
  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
    (fupd_mask_subseteq (E1 := E) (E2 := ∅) (coPset_empty_subset E)) .rfl)).trans
    (fupd_frame_r.trans (fupd_mono Iris.BI.sep_elim_right))

private theorem execStatus_beq_running : (ExecStatus.Running == ExecStatus.Running) = true := rfl

private theorem execStatus_beq_running_false {st : ExecStatus} (h : st ≠ .Running) :
    (st == .Running) = false := by
  cases st with
  | Running => exact absurd rfl h
  | _ => rfl

private theorem mtStep_not_of_groupExit {prog : X86.Program} {ms ms' : MtState} {tid : Tid}
    {st : ExecStatus} (hge : ms.shared.groupExit = some st) (hstep : MtStep prog ms tid ms') :
    False := by
  cases hstep with
  | exec h => rw [hge] at h; cases h
  | exec_nondet h => rw [hge] at h; cases h
  | exec_svc h => rw [hge] at h; cases h
  | halt_unmapped h => rw [hge] at h; cases h
  | futex_spurious_wake h => rw [hge] at h; cases h
  | futex_deadlock_stutter h => rw [hge] at h; cases h

private theorem mtStep_not_of_none {prog : X86.Program} {ms ms' : MtState} {tid : Tid}
    (hts : ms.threads tid = none) (hstep : MtStep prog ms tid ms') : False := by
  cases hstep with
  | exec _ h => rw [hts] at h; cases h
  | exec_nondet _ h => rw [hts] at h; cases h
  | exec_svc _ h => rw [hts] at h; cases h
  | halt_unmapped _ h => rw [hts] at h; cases h
  | futex_spurious_wake _ h => rw [hts] at h; cases h
  | futex_deadlock_stutter _ h => rw [hts] at h; cases h

private theorem mtStep_not_of_not_running {prog : X86.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (hts : ms.threads tid = some ts) (hrun : ts.status ≠ .Running)
    (hstep : MtStep prog ms tid ms') : False := by
  cases hstep with
  | exec _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_nondet _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_svc _ h hr => rw [hts] at h; cases h; exact hrun hr
  | halt_unmapped _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_spurious_wake _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_deadlock_stutter _ h hr => rw [hts] at h; cases h; exact hrun hr

/-! ## 1. Well-Formedness (`MtStateWf`) & Spawn Flag (`mtIsMultiThreaded`) -/

/-- Whether the process has spawned at least one worker thread (`nextTid > mainTid + 1 = 2`). -/
@[expose] def mtIsMultiThreaded (g : GhostMtState) : Bool :=
  decide (g.nextTid > mainTid + 1)

/-- Well-formedness invariant maintained across all `X86.Process.MtStep` transitions under
    CPU feature precondition `cpuPre`:
    - `cpuPre g.shared.cpu`;
    - `nextTid ≥ 2`, slot `0` is unallocated, and no slot `≥ nextTid` is allocated;
    - terminated threads (`status ≠ .Running`) are never marked blocked in `futexWait`;
    - every live thread keeps empty AVX/AVX-512 upper vector and opmask files (`vecHi`, `kmasks`),
      matching `X86ThreadCpuRel`;
    - every mapped virtual address lies below `X86_USER_VA_LIMIT` (`X86UserVaMapped`);
    - process rlimits and per-thread signal masks/pending sets satisfy `X86MtSigStateInv`;
    - `groupExit` never stores `some .Running`, and while `groupExit = none` at least one thread
      remains `.Running`;
    - `GhostMtCoupled g` couples logical thread IDs bijectively onto live OS threads. -/
@[expose] def MtStateWf (cpuPre : CpuProfile → Prop) (g : GhostMtState) : Prop :=
  cpuPre g.shared.cpu ∧
  2 ≤ g.nextTid ∧
  g.threads 0 = none ∧
  (∀ t, g.nextTid ≤ t → g.threads t = none) ∧
  (∀ t ts, g.threads t = some ts → ts.status ≠ .Running → ts.futexWait = none) ∧
  (∀ t ts, g.threads t = some ts → ts.status = .Running →
    ts.vecHi = VecHiFile.empty ∧ ts.kmasks = KMaskRegFile.empty) ∧
  X86UserVaMapped g.shared.mem ∧
  X86MtSigStateInv g ∧
  g.shared.groupExit ≠ some .Running ∧
  (g.shared.groupExit = none → ∃ t ts, g.threads t = some ts ∧ ts.status = .Running) ∧
  GhostMtCoupled g

theorem mtStateWf_coupled {cpuPre : CpuProfile → Prop} {g : GhostMtState}
    (hwf : MtStateWf cpuPre g) : GhostMtCoupled g :=
  hwf.2.2.2.2.2.2.2.2.2.2

theorem mtStateWf_procStatus_running_iff {cpuPre : CpuProfile → Prop} {g : GhostMtState}
    (hwf : MtStateWf cpuPre g) :
    g.procStatus = .Running ↔ g.shared.groupExit = none := by
  unfold GhostMtState.procStatus MtState.procStatus SharedLinuxState.procStatus GhostMtState.shared
  cases hge : g.ms.shared.groupExit with
  | none => simp
  | some st =>
    simp only [reduceCtorEq, iff_false]
    intro hst
    exact hwf.2.2.2.2.2.2.2.2.1 (by rw [GhostMtState.shared, hge, hst])

theorem mtStateWf_tid_bounds {cpuPre : CpuProfile → Prop} {g : GhostMtState}
    {t : Tid} {ts : ThreadState}
    (hwf : MtStateWf cpuPre g) (hts : g.threads t = some ts) :
    mainTid ≤ t ∧ t < g.nextTid := by
  have hne0 : t ≠ 0 := by
    intro h0; subst h0; rw [hwf.2.2.1] at hts; cases hts
  have hlt : t < g.nextTid := by
    by_cases h : t < g.nextTid
    · exact h
    · exfalso
      have hnone := hwf.2.2.2.1 t (Nat.le_of_not_lt h)
      rw [hnone] at hts; cases hts
  exact ⟨Nat.pos_of_ne_zero hne0, hlt⟩

theorem mtStateWf_only_main_of_not_multi {cpuPre : CpuProfile → Prop} {g : GhostMtState}
    (hwf : MtStateWf cpuPre g) (hnot : mtIsMultiThreaded g = false)
    {t : Tid} {ts : ThreadState} (hts : g.threads t = some ts) :
    t = mainTid := by
  have ⟨hlo, hhi⟩ := mtStateWf_tid_bounds hwf hts
  have hnext : g.nextTid ≤ mainTid + 1 := by
    have h : ¬ (g.nextTid > mainTid + 1) := by simpa [mtIsMultiThreaded] using hnot
    exact Nat.le_of_not_lt h
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hhi hnext)) hlo

theorem mtStateWf_ofSingle {cpuPre : CpuProfile → Prop} {s : X86.State}
    (hcpu : cpuPre s.cpu)
    (hrun : s.status = .Running)
    (hvec : s.vecHi = VecHiFile.empty)
    (hkm : s.kmasks = KMaskRegFile.empty)
    (hva : X86UserVaMapped s.mem)
    (hsig : X86MtSigStateInv (GhostMtState.ofSingle s)) :
    MtStateWf cpuPre (GhostMtState.ofSingle s) := by
  refine ⟨hcpu, Nat.le_refl 2, by rw [GhostMtState.ofSingle_threads]; simp [mainTid],
    fun t ht => ?_, fun t ts hts _ => ?_, fun t ts hts _ => ?_, hva, hsig, ?_, fun _ => ?_,
    ghostMtCoupled_ofSingle s⟩
  · have hne : t ≠ mainTid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) ht)
    rw [GhostMtState.ofSingle_threads]; simp [hne]
  · rw [GhostMtState.ofSingle_threads] at hts
    by_cases ht : t = mainTid
    · subst ht; simp at hts; subst hts; rfl
    · simp [ht] at hts
  · rw [GhostMtState.ofSingle_threads] at hts
    by_cases ht : t = mainTid
    · subst ht; simp at hts; subst hts; exact ⟨hvec, hkm⟩
    · simp [ht] at hts
  · simp [GhostMtState.ofSingle_shared, SharedState.ofSingle, hrun]
  · exact ⟨mainTid, ThreadState.ofSingle s, by rw [GhostMtState.ofSingle_threads]; simp, hrun⟩

theorem mtStateWf_setThread {cpuPre : CpuProfile → Prop} {g : GhostMtState} {tid : Tid}
    {ts ts' : ThreadState}
    (hwf : MtStateWf cpuPre g) (hts : g.threads tid = some ts) (hrun : ts.status = .Running)
    (hfw : ts'.status ≠ .Running → ts'.futexWait = none)
    (hvec : ts'.status = .Running → ts'.vecHi = VecHiFile.empty ∧ ts'.kmasks = KMaskRegFile.empty)
    (hsig' : (ts'.sigPending &&& ~~~ts'.sigMask) = 0#64 ∧
      (ts'.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hlive : g.shared.groupExit = none →
      ts'.status = .Running ∨ ∃ t0 ts0, t0 ≠ tid ∧ g.threads t0 = some ts0 ∧ ts0.status = .Running) :
    MtStateWf cpuPre (g.setThread tid ts') := by
  obtain ⟨os, hos⟩ := GhostMtState.threads_eq_some_iff.mp hts
  have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwf hts
  have hne0 : tid ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hlo)
  refine ⟨by rw [GhostMtState.setThread_shared]; exact hwf.1,
    by rw [GhostMtState.setThread_nextTid]; exact hwf.2.1,
    by rw [GhostMtState.setThread_threads_of_some hos]; simp [hne0.symm, hwf.2.2.1],
    fun t ht => ?_, fun t t0 ht0 hnr => ?_, fun t t0 ht0 hr => ?_,
    by rw [GhostMtState.setThread_shared]; exact hwf.2.2.2.2.2.2.1, ?_,
    by rw [GhostMtState.setThread_shared]; exact hwf.2.2.2.2.2.2.2.2.1, fun hge => ?_,
    ghostMtCoupled_setThread hwf.2.2.2.2.2.2.2.2.2.2 hos hrun⟩
  · rw [GhostMtState.setThread_nextTid] at ht
    have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    rw [GhostMtState.setThread_threads_of_some hos]; simp [hne, hwf.2.2.2.1 t ht]
  · rw [GhostMtState.setThread_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp at ht0; subst ht0; exact hfw hnr
    · simp [ht] at ht0; exact hwf.2.2.2.2.1 t t0 ht0 hnr
  · rw [GhostMtState.setThread_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp at ht0; subst ht0; exact hvec hr
    · simp [ht] at ht0; exact hwf.2.2.2.2.2.1 t t0 ht0 hr
  · refine ⟨by rw [GhostMtState.setThread_shared]; exact hwf.2.2.2.2.2.2.2.1.1, fun t t0 ht0 => ?_⟩
    rw [GhostMtState.setThread_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp at ht0; subst ht0; exact hsig'
    · simp [ht] at ht0; exact hwf.2.2.2.2.2.2.2.1.2 t t0 ht0
  · rw [GhostMtState.setThread_shared] at hge
    rcases hlive hge with hrun' | ⟨t0, ts0, hne, ht0, hr0⟩
    · exact ⟨tid, ts', by rw [GhostMtState.setThread_threads_of_some hos]; simp, hrun'⟩
    · exact ⟨t0, ts0, by rw [GhostMtState.setThread_threads_of_some hos]; simp [hne, ht0], hr0⟩

theorem mtStateWf_applyThreadSingle {cpuPre : CpuProfile → Prop} {g : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : X86.State}
    (hwf : MtStateWf cpuPre g) (hts : g.threads tid = some ts) (hrun : ts.status = .Running)
    (hcpu' : cpuPre s'.cpu)
    (hvec' : s'.status = .Running → s'.vecHi = VecHiFile.empty ∧ s'.kmasks = KMaskRegFile.empty)
    (hva' : X86UserVaMapped s'.mem)
    (hrlim' : s'.os.rlimits = {})
    (hsig' : (s'.os.sigPending &&& ~~~s'.os.sigMask) = 0#64 ∧
      (s'.os.sigPending &&& ~~~SIGABRT_MASK) = 0#64) :
    MtStateWf cpuPre (g.applyThreadSingle tid ts s') := by
  obtain ⟨os, hos⟩ := GhostMtState.threads_eq_some_iff.mp hts
  have hms := GhostMtState.applyThreadSingle_ms_of_some hos (s' := s')
  have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwf hts
  have hne0 : tid ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hlo)
  refine ⟨by simp [GhostMtState.shared, hms, MtState.applyThreadSingle, hcpu'],
    by rw [GhostMtState.applyThreadSingle_nextTid]; exact hwf.2.1,
    by rw [GhostMtState.applyThreadSingle_threads_of_some hos]; simp [hne0.symm, hwf.2.2.1],
    fun t ht => ?_, fun t t0 ht0 hnr => ?_, fun t t0 ht0 hr => ?_,
    by simp [GhostMtState.shared, hms, MtState.applyThreadSingle, hva'], ?_, ?_, fun hge' => ?_,
    ghostMtCoupled_applyThreadSingle hwf.2.2.2.2.2.2.2.2.2.2 hos hrun⟩
  · rw [GhostMtState.applyThreadSingle_nextTid] at ht
    have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    rw [GhostMtState.applyThreadSingle_threads_of_some hos]; simp [hne, hwf.2.2.2.1 t ht]
  · rw [GhostMtState.applyThreadSingle_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp at ht0; subst ht0; rfl
    · simp [ht] at ht0; exact hwf.2.2.2.2.1 t t0 ht0 hnr
  · rw [GhostMtState.applyThreadSingle_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp at ht0; subst ht0; exact hvec' hr
    · simp [ht] at ht0; exact hwf.2.2.2.2.2.1 t t0 ht0 hr
  · refine ⟨by simp [GhostMtState.shared, hms, MtState.applyThreadSingle, hrlim'], fun t t0 ht0 => ?_⟩
    rw [GhostMtState.applyThreadSingle_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp at ht0; subst ht0; exact hsig'
    · simp [ht] at ht0; exact hwf.2.2.2.2.2.2.2.1.2 t t0 ht0
  · simp only [GhostMtState.shared, hms, MtState.applyThreadSingle]
    cases hst' : s'.status with
    | Running => exact hwf.2.2.2.2.2.2.2.2.1
    | _ => simp
  · simp only [GhostMtState.shared, hms, MtState.applyThreadSingle] at hge'
    cases hst' : s'.status with
    | Running =>
      exact ⟨tid, _, by rw [GhostMtState.applyThreadSingle_threads_of_some hos]; simp only [beq_self_eq_true, ↓reduceIte]; rfl, hst'⟩
    | _ => simp [hst'] at hge'

theorem mtStateWf_spawnChild {cpuPre : CpuProfile → Prop} {g : GhostMtState} {tid os childOsTid : Tid}
    {ts parentTs childTs : ThreadState} {mem1 : Memory}
    (hwf : MtStateWf cpuPre g) (hl : g.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hchildNe0 : childOsTid ≠ 0) (hchildNeMain : childOsTid ≠ mainTid)
    (hchildLim : childOsTid < X86.Process.PID_MAX_LIMIT)
    (hchildDead : ∀ ts', g.ms.threads childOsTid = some ts' → ts'.status ≠ .Running)
    (hpRun : parentTs.status = .Running) (hpVec : parentTs.vecHi = VecHiFile.empty ∧ parentTs.kmasks = KMaskRegFile.empty)
    (hpSig : (parentTs.sigPending &&& ~~~parentTs.sigMask) = 0#64 ∧ (parentTs.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hcRun : childTs.status = .Running) (hcVec : childTs.vecHi = VecHiFile.empty ∧ childTs.kmasks = KMaskRegFile.empty)
    (hcSig : (childTs.sigPending &&& ~~~childTs.sigMask) = 0#64 ∧ (childTs.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hva1 : X86UserVaMapped mem1) :
    MtStateWf cpuPre (g.spawnChild tid parentTs childOsTid childTs mem1) := by
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwf hts
  have hge2 : 2 ≤ g.nextTid := hwf.2.1
  have hne0_tid : tid ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hlo)
  have hne0_next : g.nextLtid ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2)
  have hsh := GhostMtState.spawnChild_shared_of_some hl (parentTs := parentTs) (childOsTid := childOsTid) (childTs := childTs) (mem1 := mem1)
  have hnt := GhostMtState.spawnChild_nextTid_of_some hl (parentTs := parentTs) (childOsTid := childOsTid) (childTs := childTs) (mem1 := mem1)
  refine ⟨by rw [hsh]; exact hwf.1, by rw [hnt]; exact Nat.le_succ_of_le hge2,
    by rw [GhostMtState.spawnChild_threads_of_some hl]; simp [hne0_next.symm, hne0_tid.symm, hwf.2.2.1],
    fun t ht => ?_, fun t t0 ht0 hnr => ?_, fun t t0 ht0 hr => ?_,
    by rw [hsh]; exact hva1, ?_, by rw [hsh]; exact hwf.2.2.2.2.2.2.2.2.1,
    fun _ => ⟨g.nextLtid, childTs, by rw [GhostMtState.spawnChild_threads_of_some hl]; simp, hcRun⟩,
    ghostMtCoupled_spawnChild hwf.2.2.2.2.2.2.2.2.2.2 hl hrun hge2
      (fun t ht => GhostMtState.lthreads_eq_none_iff_threads_eq_none.mpr (hwf.2.2.2.1 t ht))
      hchildNe0 hchildNeMain hchildLim hchildDead⟩
  · rw [hnt] at ht
    have hgt_c : g.nextLtid < t := Nat.lt_of_succ_le ht
    have hne_c : t ≠ g.nextLtid := Nat.ne_of_gt hgt_c
    have hne_p : t ≠ tid := Nat.ne_of_gt (Nat.lt_trans hlt hgt_c)
    rw [GhostMtState.spawnChild_threads_of_some hl]
    simp [hne_c, hne_p, hwf.2.2.2.1 t (Nat.le_of_succ_le ht)]
  · rw [GhostMtState.spawnChild_threads_of_some hl] at ht0
    by_cases hc : t = g.nextLtid
    · subst hc; simp at ht0; subst ht0; exact absurd hcRun hnr
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at ht0
      by_cases hp : t = tid
      · subst hp; simp at ht0; subst ht0; exact absurd hpRun hnr
      · simp [hp] at ht0; exact hwf.2.2.2.2.1 t t0 ht0 hnr
  · rw [GhostMtState.spawnChild_threads_of_some hl] at ht0
    by_cases hc : t = g.nextLtid
    · subst hc; simp at ht0; subst ht0; exact hcVec
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at ht0
      by_cases hp : t = tid
      · subst hp; simp at ht0; subst ht0; exact hpVec
      · simp [hp] at ht0; exact hwf.2.2.2.2.2.1 t t0 ht0 hr
  · refine ⟨by rw [hsh]; exact hwf.2.2.2.2.2.2.2.1.1, fun t t0 ht0 => ?_⟩
    rw [GhostMtState.spawnChild_threads_of_some hl] at ht0
    by_cases hc : t = g.nextLtid
    · subst hc; simp at ht0; subst ht0; exact hcSig
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at ht0
      by_cases hp : t = tid
      · subst hp; simp at ht0; subst ht0; exact hpSig
      · simp [hp] at ht0; exact hwf.2.2.2.2.2.2.2.1.2 t t0 ht0

/-! ## 2. Blocked / Woken Futex Register Pools & Thread Continuations -/

/-- Register update performed by x86-64 Linux when a thread resumes from `FUTEX_WAIT`
    (`FUTEX_WAKE` or `futex_spurious_wake`): `RAX := 0`, `RCX := rcx'`, `R11 := r11'`. -/
@[expose, inline] def wakeRegs (rb : X86Regs) (rcx' r11' : BitVec 64) : X86Regs :=
  ((rb.writeReg64 .rax 0#64).writeReg64 .rcx rcx').writeReg64 .r11 r11'

theorem x86RegsOfThread_wake (ts : ThreadState) (rcx' r11' : BitVec 64) :
    x86RegsOfThread { (ts.syscallRet 0#64 ts.rip rcx' r11') with futexWait := none } =
      wakeRegs (x86RegsOfThread ts) rcx' r11' := rfl

/-- Per-thread register ownership held inside `MtStateInterpStop` for thread `t` iff `t` is
    currently blocked in `FUTEX_WAIT` (`status = .Running ∧ futexWait.isSome`). -/
def blockedRegOfThread {Extra : ExtraGF} (g : GhostMtState) (t : Tid) : X86MtIPropFor Extra :=
  match g.threads t with
  | some ts =>
    if ts.status == .Running && ts.futexWait.isSome then
      regsOwnAt t (x86RegsOfThread ts)
    else iprop(emp)
  | none => iprop(emp)

/-- Separating conjunction of `blockedRegOfThread g t` for all `1 ≤ t ≤ k`. -/
def blockedRegsPool {Extra : ExtraGF} (g : GhostMtState) : Nat → X86MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(blockedRegsPool g k ∗ blockedRegOfThread g (k + 1))

/-- Per-thread register ownership handed back to thread `t ≠ tid` when `t` transitions from
    blocked (`futexWait.isSome`) to runnable (`futexWait.isNone`) in a step by `tid`. -/
def wokenRegOfThread {Extra : ExtraGF} (g g' : GhostMtState) (tid t : Tid) : X86MtIPropFor Extra :=
  if t = tid then iprop(emp)
  else match g.threads t, g'.threads t with
    | some ts, some ts' =>
      if ts.status == .Running && ts.futexWait.isSome &&
         ts'.status == .Running && ts'.futexWait.isNone then
        regsOwnAt t (x86RegsOfThread ts')
      else iprop(emp)
    | _, _ => iprop(emp)

/-- Separating conjunction of `wokenRegOfThread g g' tid t` for all `1 ≤ t ≤ k`. -/
def wokenRegsPool {Extra : ExtraGF} (g g' : GhostMtState) (tid : Tid) : Nat → X86MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(wokenRegsPool g g' tid k ∗ wokenRegOfThread g g' tid (k + 1))

theorem blockedRegOfThread_eq {Extra : ExtraGF} (g : GhostMtState) (t : Tid) :
    blockedRegOfThread (Extra := Extra) g t =
      match g.threads t with
      | some ts =>
        if ts.status == .Running && ts.futexWait.isSome then
          regsOwnAt t (x86RegsOfThread ts)
        else iprop(emp)
      | none => iprop(emp) := by rfl

theorem blockedRegsPool_zero {Extra : ExtraGF} (g : GhostMtState) :
    blockedRegsPool (Extra := Extra) g 0 = iprop(emp) := by rfl

theorem blockedRegsPool_succ {Extra : ExtraGF} (g : GhostMtState) (k : Nat) :
    blockedRegsPool (Extra := Extra) g (k + 1) =
      iprop(blockedRegsPool g k ∗ blockedRegOfThread g (k + 1)) := by rfl

theorem wokenRegOfThread_eq {Extra : ExtraGF} (g g' : GhostMtState) (tid t : Tid) :
    wokenRegOfThread (Extra := Extra) g g' tid t =
      if t = tid then iprop(emp)
      else match g.threads t, g'.threads t with
        | some ts, some ts' =>
          if ts.status == .Running && ts.futexWait.isSome &&
             ts'.status == .Running && ts'.futexWait.isNone then
            regsOwnAt t (x86RegsOfThread ts')
          else iprop(emp)
        | _, _ => iprop(emp) := by rfl

theorem wokenRegsPool_zero {Extra : ExtraGF} (g g' : GhostMtState) (tid : Tid) :
    wokenRegsPool (Extra := Extra) g g' tid 0 = iprop(emp) := by rfl

theorem wokenRegsPool_succ {Extra : ExtraGF} (g g' : GhostMtState) (tid : Tid) (k : Nat) :
    wokenRegsPool (Extra := Extra) g g' tid (k + 1) =
      iprop(wokenRegsPool g g' tid k ∗ wokenRegOfThread g g' tid (k + 1)) := by rfl

theorem blockedRegsPool_congr {Extra : ExtraGF} {g1 g2 : GhostMtState} {k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → blockedRegOfThread (Extra := Extra) g1 t = blockedRegOfThread g2 t) :
    blockedRegsPool (Extra := Extra) g1 k = blockedRegsPool g2 k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [blockedRegsPool_succ, blockedRegsPool_succ,
        ih (fun t h1 hle => h t h1 (Nat.le_succ_of_le hle)),
        h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _)]

theorem blockedRegsPool_ofSingle {Extra : ExtraGF} (s : X86.State) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      blockedRegsPool (GhostMtState.ofSingle s) ((GhostMtState.ofSingle s).nextTid - 1) := by
  change (iprop(emp) : X86MtIPropFor Extra) ⊢ iprop(emp ∗ blockedRegOfThread (GhostMtState.ofSingle s) 1)
  have h1 : blockedRegOfThread (Extra := Extra) (GhostMtState.ofSingle s) 1 = iprop(emp) := by
    rw [blockedRegOfThread_eq, GhostMtState.ofSingle_threads]
    simp [mainTid, ThreadState.ofSingle]
  rw [h1]
  exact Iris.BI.emp_sep.mpr

theorem blockedRegsPool_applyThreadSingle {Extra : ExtraGF} {g : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : X86.State}
    (hts : g.threads tid = some ts) (hawake : ts.futexWait = none) :
    blockedRegsPool (Extra := Extra) (g.applyThreadSingle tid ts s')
      ((g.applyThreadSingle tid ts s').nextTid - 1) =
      blockedRegsPool g (g.nextTid - 1) := by
  obtain ⟨os, hos⟩ := GhostMtState.threads_eq_some_iff.mp hts
  rw [GhostMtState.applyThreadSingle_nextTid]
  refine blockedRegsPool_congr fun t _ _ => ?_
  rw [blockedRegOfThread_eq, blockedRegOfThread_eq, GhostMtState.applyThreadSingle_threads_of_some hos]
  by_cases ht : t = tid
  · subst ht; simp [hts, hawake]
  · simp [ht]

theorem blockedRegsPool_setThread_awake {Extra : ExtraGF} {g : GhostMtState} {tid : Tid}
    {ts ts' : ThreadState} (hts : g.threads tid = some ts)
    (hawake : ts.futexWait = none) (hawake' : ts'.futexWait = none) :
    blockedRegsPool (Extra := Extra) (g.setThread tid ts') ((g.setThread tid ts').nextTid - 1) =
      blockedRegsPool g (g.nextTid - 1) := by
  obtain ⟨os, hos⟩ := GhostMtState.threads_eq_some_iff.mp hts
  rw [GhostMtState.setThread_nextTid]
  refine blockedRegsPool_congr fun t _ _ => ?_
  rw [blockedRegOfThread_eq, blockedRegOfThread_eq, GhostMtState.setThread_threads_of_some hos]
  by_cases ht : t = tid
  · subst ht; simp [hts, hawake, hawake']
  · simp [ht]

/-- Deposit thread `tid`'s register ownership into `blockedRegsPool` when `tid` blocks in
    `FUTEX_WAIT` (`ts.futexWait = none`, `ts'.status = .Running`, `ts'.futexWait = some uaddr`). -/
theorem blockedRegsPool_insert_blocked {Extra : ExtraGF}
    {g g' : GhostMtState} {tid k : Nat} {ts ts' : ThreadState} {uaddr : BitVec 64}
    (h1 : 1 ≤ tid) (hle : tid ≤ k)
    (hts : g.threads tid = some ts) (hawake : ts.futexWait = none)
    (hts' : g'.threads tid = some ts') (hrun' : ts'.status = .Running)
    (hfw' : ts'.futexWait = some uaddr)
    (hother : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid → g'.threads t = g.threads t) :
    iprop(blockedRegsPool (Extra := Extra) g k ∗ regsOwnAt tid (x86RegsOfThread ts')) ⊢
      blockedRegsPool g' k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [blockedRegsPool_succ, blockedRegsPool_succ]
    by_cases heq : m + 1 = tid
    · subst heq
      have hpool_eq : blockedRegsPool (Extra := Extra) g' m = blockedRegsPool g m := by
        refine blockedRegsPool_congr fun t ht1 htm => ?_
        have hne : t ≠ m + 1 := by omega
        rw [blockedRegOfThread_eq, blockedRegOfThread_eq,
            hother t ht1 (Nat.le_succ_of_le htm) hne]
      have hblk_pre : blockedRegOfThread (Extra := Extra) g (m + 1) = iprop(emp) := by
        rw [blockedRegOfThread_eq]; simp [hts, hawake]
      have hblk_post : blockedRegOfThread (Extra := Extra) g' (m + 1) =
          regsOwnAt (m + 1) (x86RegsOfThread ts') := by
        rw [blockedRegOfThread_eq]; simp [hts', hrun', execStatus_beq_running, hfw']
      rw [hpool_eq, hblk_pre, hblk_post]
      exact Iris.BI.sep_mono Iris.BI.sep_emp.mp .rfl
    · have hne : m + 1 ≠ tid := heq
      have hblk_eq : blockedRegOfThread (Extra := Extra) g' (m + 1) =
          blockedRegOfThread g (m + 1) := by
        rw [blockedRegOfThread_eq, blockedRegOfThread_eq,
            hother (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) hne]
      rw [hblk_eq]
      exact swap3.trans (Iris.BI.sep_mono
        (ih (by omega) (fun t ht1 htm hnt => hother t ht1 (Nat.le_succ_of_le htm) hnt)) .rfl)

/-- Extract thread `tid`'s register ownership from `blockedRegsPool` when `tid` wakes from
    `FUTEX_WAIT` (`ts.status = .Running`, `ts.futexWait = some uaddr`, `ts'.futexWait = none`). -/
theorem blockedRegsPool_remove_blocked {Extra : ExtraGF}
    {g : GhostMtState} {tid k : Nat} {ts ts' : ThreadState} {uaddr : BitVec 64}
    (h1 : 1 ≤ tid) (hle : tid ≤ k)
    (hts : g.threads tid = some ts) (hrun : ts.status = .Running)
    (hfw : ts.futexWait = some uaddr) (hfw' : ts'.futexWait = none) :
    blockedRegsPool (Extra := Extra) g k ⊢
      iprop(blockedRegsPool (g.setThread tid ts') k ∗ regsOwnAt tid (x86RegsOfThread ts)) := by
  obtain ⟨os, hos⟩ := GhostMtState.threads_eq_some_iff.mp hts
  induction k with
  | zero => omega
  | succ m ih =>
    rw [blockedRegsPool_succ, blockedRegsPool_succ]
    by_cases heq : m + 1 = tid
    · subst heq
      have hpool_eq : blockedRegsPool (Extra := Extra) (g.setThread (m + 1) ts') m =
          blockedRegsPool g m := by
        refine blockedRegsPool_congr fun t _ htm => ?_
        have hne : t ≠ m + 1 := by omega
        rw [blockedRegOfThread_eq, blockedRegOfThread_eq, GhostMtState.setThread_threads_of_some hos]
        simp [hne]
      have hblk_pre : blockedRegOfThread (Extra := Extra) g (m + 1) =
          regsOwnAt (m + 1) (x86RegsOfThread ts) := by
        rw [blockedRegOfThread_eq]; simp [hts, hrun, execStatus_beq_running, hfw]
      have hblk_post : blockedRegOfThread (Extra := Extra) (g.setThread (m + 1) ts') (m + 1) =
          iprop(emp) := by
        rw [blockedRegOfThread_eq, GhostMtState.setThread_threads_of_some hos]; simp [hfw']
      rw [hpool_eq, hblk_pre, hblk_post]
      exact Iris.BI.sep_mono Iris.BI.sep_emp.mpr .rfl
    · have hne : m + 1 ≠ tid := heq
      have hblk_eq : blockedRegOfThread (Extra := Extra) (g.setThread tid ts') (m + 1) =
          blockedRegOfThread g (m + 1) := by
        rw [blockedRegOfThread_eq, blockedRegOfThread_eq, GhostMtState.setThread_threads_of_some hos]
        simp [hne]
      rw [hblk_eq]
      exact (Iris.BI.sep_mono (ih (by omega)) .rfl).trans swap3

theorem wokenRegsPool_trivial {Extra : ExtraGF} {g g' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid → wokenRegOfThread (Extra := Extra) g g' tid t = iprop(emp)) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g g' tid k := by
  induction k with
  | zero => exact .rfl
  | succ m ih =>
    rw [wokenRegsPool_succ]
    have hlast : wokenRegOfThread (Extra := Extra) g g' tid (m + 1) = iprop(emp) := by
      by_cases heq : m + 1 = tid
      · simp [wokenRegOfThread, heq]
      · exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) heq
    rw [hlast]
    exact Iris.BI.sep_emp.mpr.trans
      (Iris.BI.sep_mono (ih fun t h1 hle hne => h t h1 (Nat.le_succ_of_le hle) hne) .rfl)

theorem wokenRegsPool_same_other {Extra : ExtraGF} {g g' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid → g'.threads t = g.threads t) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g g' tid k := by
  refine wokenRegsPool_trivial fun t ht1 htk hne => ?_
  rw [wokenRegOfThread_eq, ite_eq_right (fun hc => absurd hc hne), h t ht1 htk hne]
  cases g.threads t with
  | none => rfl
  | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]

theorem wokenRegsPool_applyThreadSingle {Extra : ExtraGF} {g : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : X86.State} :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      wokenRegsPool g (g.applyThreadSingle tid ts s') tid (g.nextTid - 1) :=
  wokenRegsPool_same_other fun _ _ _ hne => GhostMtState.applyThreadSingle_threads_ne g ts s' hne

theorem wokenRegsPool_setThread {Extra : ExtraGF} {g : GhostMtState} {tid : Tid}
    {ts' : ThreadState} :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ wokenRegsPool g (g.setThread tid ts') tid (g.nextTid - 1) :=
  wokenRegsPool_same_other fun _ _ _ hne => GhostMtState.setThread_threads_ne g ts' hne

/-! ## 3. State Interpretation (`MtStateInterpStop`) & Weakest Precondition (`wpStop`) -/

/-- Unified Iris-x86-64 machine state interpretation `MtStateInterpStop`:
    couples authoritative ghost machine state `ownMtStateAuth g`, spawn authority
    `ownSpawnAuth (mtIsMultiThreaded g)`, well-formedness `MtStateWf cpuPre g`,
    every-step invariant `always g.ms tr`, running-or-stopped condition
    `g.procStatus = .Running ∨ stop g.ms tr`, and the futex-blocked register pool
    `blockedRegsPool g (g.nextTid - 1)` while running. -/
def MtStateInterpStop {Extra : ExtraGF}
    (_prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (g : GhostMtState) (tr : List X86.Effect)
    (always : MtState → List X86.Effect → Prop := fun _ _ => True)
    (cpuPre : CpuProfile → Prop := fun _ => True) : X86MtIPropFor Extra :=
  iprop(
    ownMtStateAuth g ∗
    ownSpawnAuth (mtIsMultiThreaded g) ∗
    ⌜MtStateWf cpuPre g⌝ ∗
    ⌜always g.ms tr⌝ ∗
    ⌜g.procStatus = .Running ∨ stop g.ms tr⌝ ∗
    (if g.shared.groupExit.isNone then blockedRegsPool g (g.nextTid - 1) else emp)
  )

theorem mtStateInterpStop_eq {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (g : GhostMtState) (tr : List X86.Effect)
    (always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop) :
    MtStateInterpStop (Extra := Extra) prog stop g tr always cpuPre =
      iprop(
        ownMtStateAuth g ∗
        ownSpawnAuth (mtIsMultiThreaded g) ∗
        ⌜MtStateWf cpuPre g⌝ ∗
        ⌜always g.ms tr⌝ ∗
        ⌜g.procStatus = .Running ∨ stop g.ms tr⌝ ∗
        (if g.shared.groupExit.isNone then blockedRegsPool g (g.nextTid - 1) else emp)
      ) := by rfl

theorem mtStateInterpStop_intro {Extra : ExtraGF}
    {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {g : GhostMtState} {tr : List X86.Effect}
    (hwf : MtStateWf cpuPre g)
    (halw : always g.ms tr)
    (hstop : g.procStatus = .Running ∨ stop g.ms tr) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗
          ownSpawnAuth (mtIsMultiThreaded g) ∗
          (if g.shared.groupExit.isNone then blockedRegsPool g (g.nextTid - 1) else emp)) ⊢
      MtStateInterpStop prog stop g tr always cpuPre := by
  unfold MtStateInterpStop
  exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (sep_pure_intro_l hwf (sep_pure_intro_l halw (sep_pure_intro_l hstop .rfl))))

/-- Carrier type for x86-64 CPS weakest preconditions over `{Extra : ExtraGF}`. -/
abbrev WpCarrier (Extra : ExtraGF) :=
  Tid → CoPset → BitVec 64 → X86MtIPropFor Extra

/-- Single-step progress predicate for logical thread `tid` in ghost state `g` under `prog`. -/
def ThreadCanStepOrDone (prog : X86.Program) (g : GhostMtState) (tid : Tid) : Prop :=
  g.shared.groupExit.isSome ∨
  (match g.lthreads tid with
   | none => True
   | some (os, ts) => ts.isRunnable = false ∨ ∃ ms', MtStep prog g.ms os ms')

theorem threadCanStepOrDone_eq (prog : X86.Program) (g : GhostMtState) (tid : Tid) :
    ThreadCanStepOrDone prog g tid =
      (g.shared.groupExit.isSome ∨
       (match g.lthreads tid with
        | none => True
        | some (os, ts) => ts.isRunnable = false ∨ ∃ ms', MtStep prog g.ms os ms')) := by rfl

/-- Post-step status of thread `tid` in `g'`: runnable at `rip`, blocked in `FUTEX_WAIT` at
    post-`SYSCALL` resume address `rip` with saved register bank `rb`, or exited/done. -/
inductive ThreadNext where
  | running (rip : BitVec 64)
  | blocked (rip : BitVec 64) (rb : X86Regs)
  | exited

/-- Compute the post-step status `ThreadNext` of logical thread `tid` in ghost state `g'`. -/
def threadNext (g' : GhostMtState) (tid : Tid) : ThreadNext :=
  if g'.shared.groupExit.isSome then .exited
  else match g'.threads tid with
    | some ts' =>
      if ts'.status == .Running then
        match ts'.futexWait with
        | none => .running ts'.rip
        | some _ => .blocked ts'.rip (x86RegsOfThread ts')
      else .exited
    | none => .exited

theorem threadNext_eq (g' : GhostMtState) (tid : Tid) :
    threadNext g' tid =
      (if g'.shared.groupExit.isSome then .exited
       else match g'.threads tid with
         | some ts' =>
           if ts'.status == .Running then
             match ts'.futexWait with
             | none => .running ts'.rip
             | some _ => .blocked ts'.rip (x86RegsOfThread ts')
           else .exited
         | none => .exited) := by rfl

/-- Continuation WP associated with a `ThreadNext` outcome for thread `tid` at mask `E`:
    - `.exited` → `emp`,
    - `.running rip'` → `wp tid E rip'`,
    - `.blocked rip' rb'` → wake-up wand over arbitrary `RCX`/`R11` havoc:
      `∀ rcx' r11', regsOwnAt tid (wakeRegs rb' rcx' r11') -∗ wp tid E rip'`. -/
def threadContOf {Extra : ExtraGF}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) : ThreadNext → X86MtIPropFor Extra
  | .exited => iprop(emp)
  | .running rip' => wp tid E rip'
  | .blocked rip' rb' =>
    iprop(∀ (rcx' r11' : BitVec 64), regsOwnAt tid (wakeRegs rb' rcx' r11') -∗ wp tid E rip')

/-- Continuation WP required for logical thread `tid` at mask `E` in ghost state `g'`. -/
def threadCont {Extra : ExtraGF}
    (wp : WpCarrier Extra) (g' : GhostMtState) (tid : Tid) (E : CoPset) : X86MtIPropFor Extra :=
  threadContOf wp tid E (threadNext g' tid)

theorem threadContOf_exited {Extra : ExtraGF}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) :
    threadContOf wp tid E .exited = iprop(emp) := by rfl

theorem threadContOf_running {Extra : ExtraGF}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (rip' : BitVec 64) :
    threadContOf wp tid E (.running rip') = wp tid E rip' := by rfl

theorem threadContOf_blocked {Extra : ExtraGF}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (rip' : BitVec 64) (rb' : X86Regs) :
    threadContOf wp tid E (.blocked rip' rb') =
      iprop(∀ (rcx' r11' : BitVec 64), regsOwnAt tid (wakeRegs rb' rcx' r11') -∗ wp tid E rip') := by rfl

theorem threadCont_eq {Extra : ExtraGF}
    (wp : WpCarrier Extra) (g' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadCont wp g' tid E = threadContOf wp tid E (threadNext g' tid) := by rfl

private theorem threadContOf_mono {Extra : ExtraGF}
    {W1 W2 : WpCarrier Extra} (h : ∀ t e r, W1 t e r ⊢ W2 t e r)
    (tid : Tid) (E : CoPset) (tn : ThreadNext) :
    threadContOf W1 tid E tn ⊢ threadContOf W2 tid E tn := by
  cases tn with
  | exited => exact .rfl
  | running rip' => exact h tid E rip'
  | blocked rip' rb' =>
    exact Iris.BI.forall_mono fun _ => Iris.BI.forall_mono fun _ => Iris.BI.wand_mono .rfl (h tid E rip')

private theorem threadCont_mono {Extra : ExtraGF}
    {W1 W2 : WpCarrier Extra} (h : ∀ t e r, W1 t e r ⊢ W2 t e r)
    (g' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadCont W1 g' tid E ⊢ threadCont W2 g' tid E :=
  threadContOf_mono h tid E (threadNext g' tid)

private theorem threadCont_ne {Extra : ExtraGF} {n : Nat}
    {W1 W2 : WpCarrier Extra} (h : W1 ≡{n}≡ W2)
    (g' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadCont W1 g' tid E ≡{n}≡ threadCont W2 g' tid E := by
  unfold threadCont threadContOf
  cases threadNext g' tid with
  | exited => exact OFE.Dist.rfl
  | running rip' => exact h tid E rip'
  | blocked rip' rb' =>
    apply Iris.BI.forall_ne; intro rcx'
    apply Iris.BI.forall_ne; intro r11'
    exact Iris.BI.wand_ne.ne .rfl (h tid E rip')

/-- Single-step atomic WP modality `wpOneStepStop`: opens mask `E` to `∅`, either discharges
    immediately via `⌜stop g.ms tr⌝` or executes one atomic `MtStep prog g.ms os ms'` at `rip`
    minting `£ 1` later credit, advancing the ghost state `g → g'` with `g'.ms = ms'`, restoring
    `MtStateInterpStop`, returning `Post (threadNext g' tid)` plus `wokenRegsPool`, and handing any
    newly spawned child logical thread `g.nextTid` to `childWp`. -/
def wpOneStepStop {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (rip : BitVec 64)
    (Post : ThreadNext → X86MtIPropFor Extra)
    (always : MtState → List X86.Effect → Prop := fun _ _ => True)
    (cpuPre : CpuProfile → Prop := fun _ => True) : X86MtIPropFor Extra :=
  iprop(∀ (g : GhostMtState) (tr : List X86.Effect),
    MtStateInterpStop prog stop g tr always cpuPre -∗
    ⌜∀ ts, g.threads tid = some ts → ts.status = .Running → ts.rip = rip ∧ ts.futexWait = none⌝ -∗
    |={E, ∅}=> (
      ⌜stop g.ms tr⌝ ∨
      (⌜ThreadCanStepOrDone prog g tid⌝ ∗
       ∀ (os : Tid) (ms' : MtState),
         ⌜(∃ ts, g.lthreads tid = some (os, ts) ∧ ts.status = .Running ∧ ts.futexWait = none) ∧
           MtStep prog g.ms os ms'⌝ -∗
         ▷ ((£ 1 : X86MtIPropFor Extra) -∗
           |={∅, E}=> (
             ∃ g' : GhostMtState,
               ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
               MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
               Post (threadNext g' tid) ∗
               wokenRegsPool g g' tid (g.nextTid - 1) ∗
               (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤
                else emp))))))

theorem wpOneStepStop_eq {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (rip : BitVec 64)
    (Post : ThreadNext → X86MtIPropFor Extra)
    (always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop) :
    wpOneStepStop prog stop childWp tid E rip Post always cpuPre =
      iprop(∀ (g : GhostMtState) (tr : List X86.Effect),
        MtStateInterpStop prog stop g tr always cpuPre -∗
        ⌜∀ ts, g.threads tid = some ts → ts.status = .Running → ts.rip = rip ∧ ts.futexWait = none⌝ -∗
        |={E, ∅}=> (
          ⌜stop g.ms tr⌝ ∨
          (⌜ThreadCanStepOrDone prog g tid⌝ ∗
           ∀ (os : Tid) (ms' : MtState),
             ⌜(∃ ts, g.lthreads tid = some (os, ts) ∧ ts.status = .Running ∧ ts.futexWait = none) ∧
               MtStep prog g.ms os ms'⌝ -∗
             ▷ ((£ 1 : X86MtIPropFor Extra) -∗
               |={∅, E}=> (
                 ∃ g' : GhostMtState,
                   ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                   MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                   Post (threadNext g' tid) ∗
                   wokenRegsPool g g' tid (g.nextTid - 1) ∗
                   (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤
                    else emp)))))) := by rfl

/-- Contractive one-step operator for the guarded fixpoint `wpStop`. -/
def wpPreStop {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (always : MtState → List X86.Effect → Prop := fun _ _ => True)
    (cpuPre : CpuProfile → Prop := fun _ => True)
    (wp : WpCarrier Extra) : WpCarrier Extra :=
  fun tid E rip => wpOneStepStop prog stop wp tid E rip (threadContOf wp tid E) always cpuPre

theorem wpPreStop_eq {Extra : ExtraGF}
    (prog : X86.Program)
    (stop always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop)
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (rip : BitVec 64) :
    wpPreStop prog stop always cpuPre wp tid E rip =
      wpOneStepStop prog stop wp tid E rip (threadContOf wp tid E) always cpuPre := by rfl

instance wpPreStop_contractive {Extra : ExtraGF}
    (prog : X86.Program)
    (stop always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop) :
    OFE.Contractive (wpPreStop (Extra := Extra) prog stop always cpuPre) where
  distLater_dist {n W1 W2} hdist tid E rip := by
    unfold wpPreStop wpOneStepStop
    apply Iris.BI.forall_ne; intro g
    apply Iris.BI.forall_ne; intro tr
    apply Iris.BI.wand_ne.ne .rfl
    apply Iris.BI.wand_ne.ne .rfl
    apply fupd_ne.ne
    apply Iris.BI.or_ne.ne .rfl
    apply Iris.BI.sep_ne.ne .rfl
    apply Iris.BI.forall_ne; intro os
    apply Iris.BI.forall_ne; intro ms'
    apply Iris.BI.wand_ne.ne .rfl
    apply (OFE.Contractive.distLater_dist (f := BIBase.later (PROP := X86MtIPropFor Extra)))
    intro m hm
    apply Iris.BI.wand_ne.ne .rfl
    apply fupd_ne.ne
    apply Iris.BI.exists_ne; intro g'
    apply Iris.BI.sep_ne.ne .rfl
    apply Iris.BI.sep_ne.ne .rfl
    apply Iris.BI.sep_ne.ne
    · exact threadCont_ne (hdist m hm) g' tid E
    · apply Iris.BI.sep_ne.ne .rfl
      split
      · exact threadCont_ne (hdist m hm) g' g.nextTid ⊤
      · exact OFE.Dist.rfl

/-- Carrier-valued Banach fixed point `wpStopCarrier` of `wpPreStop`. -/
def wpStopCarrier {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (always : MtState → List X86.Effect → Prop := fun _ _ => True)
    (cpuPre : CpuProfile → Prop := fun _ => True) : WpCarrier Extra :=
  Iris.fixpoint (wpPreStop (Extra := Extra) prog stop always cpuPre)

/-- Guarded partial-correctness weakest precondition `wpStop` for thread `tid` at mask `E` and
    instruction pointer `rip`. -/
def wpStop {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (tid : Tid) (E : CoPset) (rip : BitVec 64)
    (always : MtState → List X86.Effect → Prop := fun _ _ => True)
    (cpuPre : CpuProfile → Prop := fun _ => True) : X86MtIPropFor Extra :=
  wpStopCarrier prog stop always cpuPre tid E rip

theorem wpStop_eq_carrier {Extra : ExtraGF}
    (prog : X86.Program)
    (stop always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop)
    (tid : Tid) (E : CoPset) (rip : BitVec 64) :
    wpStop (Extra := Extra) prog stop tid E rip always cpuPre =
      wpStopCarrier prog stop always cpuPre tid E rip := by rfl

theorem wpStop_unfold {Extra : ExtraGF}
    (prog : X86.Program)
    (stop : MtState → List X86.Effect → Prop)
    (tid : Tid) (E : CoPset) (rip : BitVec 64)
    (always : MtState → List X86.Effect → Prop)
    (cpuPre : CpuProfile → Prop) :
    wpStop (Extra := Extra) prog stop tid E rip always cpuPre =
      wpPreStop prog stop always cpuPre (wpStopCarrier prog stop always cpuPre) tid E rip := by
  unfold wpStop wpStopCarrier
  have h := Iris.fixpoint_unfold
    (f := ⟨wpPreStop (Extra := Extra) prog stop always cpuPre, inferInstance⟩)
  exact congrFun (congrFun (congrFun h tid) E) rip

/-! ## 4. Core WP Laws (`wpStop_fupd`, `wpStop_mono_mask`, `wpStop_frame_r`, `wpStop_loeb`, Invariants) -/

/-- General Iris Löb induction in entailment form: `(▷ P ⊢ P) → (emp ⊢ P)`. -/
theorem mt_loeb {Extra : ExtraGF} {P : X86MtIPropFor Extra}
    (h : iprop(▷ P) ⊢ P) : (iprop(emp) : X86MtIPropFor Extra) ⊢ P :=
  (Iris.BI.imp_intro (Iris.BI.and_elim_r.trans h)).trans Iris.BI.loeb

/-- Persistent Iris Löb induction: `(▷ □ P ⊢ P) → (emp ⊢ □ P)`. -/
theorem mt_loeb_pers {Extra : ExtraGF} {P : X86MtIPropFor Extra}
    (h : iprop(▷ □ P) ⊢ P) : (iprop(emp) : X86MtIPropFor Extra) ⊢ iprop(□ P) :=
  mt_loeb (Iris.BI.intuitionistically_intro h)

/-- Intuitionistic-implication Löb rule: `(▷ P → P) ⊢ P`. -/
theorem wpStop_loeb_imp {Extra : ExtraGF} {P : X86MtIPropFor Extra} :
    iprop(▷ P → P) ⊢ P :=
  Iris.BI.loeb

/-- Persistent-wand Löb rule: `□ (▷ P -∗ P) ⊢ P`. -/
theorem wpStop_loeb_pers {Extra : ExtraGF} {P : X86MtIPropFor Extra} :
    iprop(□ (▷ P -∗ P)) ⊢ P := by
  have h : iprop(▷ (□ (▷ P -∗ P) -∗ P)) ⊢ iprop(□ (▷ P -∗ P) -∗ P) := by
    apply Iris.BI.wand_intro
    have hdup : iprop(□ (▷ P -∗ P)) ⊢ iprop(□ (▷ P -∗ P) ∗ □ (▷ P -∗ P)) :=
      Iris.BI.intuitionistically_sep_idem.mpr
    refine (Iris.BI.sep_mono .rfl hdup).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono
      ((Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans
        (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono (Iris.BI.wand_elim .rfl))))
      Iris.BI.intuitionistically_elim).trans ?_
    exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
  exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono (mt_loeb h) .rfl).trans (Iris.BI.wand_elim .rfl))

/-- Step-indexed Löb induction specialized to `wpStop` over instruction pointers `rip`. -/
theorem wpStop_loeb {Extra : ExtraGF}
    {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset}
    {P : BitVec 64 → X86MtIPropFor Extra}
    (h : iprop(▷ (∀ rip, P rip -∗ wpStop prog stop tid E rip always cpuPre)) ⊢
         iprop(∀ rip, P rip -∗ wpStop prog stop tid E rip always cpuPre)) :
    ∀ rip, P rip ⊢ wpStop prog stop tid E rip always cpuPre := by
  have hall : (iprop(emp) : X86MtIPropFor Extra) ⊢
      iprop(∀ rip, P rip -∗ wpStop prog stop tid E rip always cpuPre) := mt_loeb h
  intro rip
  exact Iris.BI.emp_sep.mpr.trans
    ((Iris.BI.sep_mono (hall.trans (Iris.BI.forall_elim rip)) .rfl).trans (Iris.BI.wand_elim .rfl))

private theorem wpOneStepStop_apply_ms {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} (g : GhostMtState) (tr : List X86.Effect) :
    iprop((wpOneStepStop prog stop childWp tid E rip Post always cpuPre ∗
           MtStateInterpStop prog stop g tr always cpuPre) ∗
          ⌜∀ ts, g.threads tid = some ts → ts.status = .Running → ts.rip = rip ∧ ts.futexWait = none⌝) ⊢
      |={E, ∅}=> (
        ⌜stop g.ms tr⌝ ∨
        (⌜ThreadCanStepOrDone prog g tid⌝ ∗
         ∀ (os : Tid) (ms' : MtState),
           ⌜(∃ ts, g.lthreads tid = some (os, ts) ∧ ts.status = .Running ∧ ts.futexWait = none) ∧
             MtStep prog g.ms os ms'⌝ -∗
           ▷ ((£ 1 : X86MtIPropFor Extra) -∗
             |={∅, E}=> (
               ∃ g' : GhostMtState,
                 ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                 MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                 Post (threadNext g' tid) ∗
                 wokenRegsPool g g' tid (g.nextTid - 1) ∗
                 (if g'.nextTid > g.nextTid then threadCont childWp g' g.nextTid ⊤
                  else emp))))) := by
  unfold wpOneStepStop
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim
    ((Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) g).trans (Iris.BI.forall_elim tr))) .rfl).trans ?_
  exact Iris.BI.wand_elim .rfl

theorem wpOneStepStop_mono {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {childWp1 childWp2 : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post1 Post2 : ThreadNext → X86MtIPropFor Extra}
    (hChild : ∀ t e r, childWp1 t e r ⊢ childWp2 t e r)
    (hPost : ∀ tn, Post1 tn ⊢ Post2 tn) :
    wpOneStepStop prog stop childWp1 tid E rip Post1 always cpuPre ⊢
      wpOneStepStop prog stop childWp2 tid E rip Post2 always cpuPre := by
  unfold wpOneStepStop
  refine Iris.BI.forall_mono fun g => Iris.BI.forall_mono fun tr =>
    Iris.BI.wand_mono .rfl (Iris.BI.wand_mono .rfl (fupd_mono (Iris.BI.or_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.forall_mono fun os => Iris.BI.forall_mono fun ms' =>
        Iris.BI.wand_mono .rfl (Iris.BI.later_mono (Iris.BI.wand_mono .rfl
          (fupd_mono (Iris.BI.exists_mono fun g' => ?_)))))))))
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (hPost _) (Iris.BI.sep_mono .rfl ?_)))
  split
  · exact threadCont_mono hChild g' g.nextTid ⊤
  · exact .rfl

theorem wpOneStepStop_frame_r {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} {R : X86MtIPropFor Extra} :
    iprop(wpOneStepStop prog stop childWp tid E rip Post always cpuPre ∗ R) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(Post tn ∗ R)) always cpuPre := by
  refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono swap3 .rfl).trans swap3).trans ?_
  refine (Iris.BI.sep_mono (wpOneStepStop_apply_ms g tr) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_or_distrib_l.trans (Iris.BI.or_mono Iris.BI.sep_elim_left ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' => ?_
  apply Iris.BI.wand_intro
  refine swap3.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim
    ((Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'))) .rfl).trans ?_
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_exists_pull_l.trans (Iris.BI.exists_elim fun g' => exists_intro_trans g' ?_)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl swap3)))

/-- Frame `▷ R` across a single atomic step, stripping `▷` after the step completes. -/
theorem wpOneStepStop_later_frame_r {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} {R : X86MtIPropFor Extra} :
    iprop(wpOneStepStop prog stop childWp tid E rip Post always cpuPre ∗ ▷ R) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(Post tn ∗ R)) always cpuPre := by
  refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono swap3 .rfl).trans swap3).trans ?_
  refine (Iris.BI.sep_mono (wpOneStepStop_apply_ms g tr) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_or_distrib_l.trans (Iris.BI.or_mono Iris.BI.sep_elim_left ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' => ?_
  apply Iris.BI.wand_intro
  refine swap3.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim
    ((Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'))) .rfl).trans ?_
  refine Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_)
  apply Iris.BI.wand_intro
  refine swap3.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_exists_pull_l.trans (Iris.BI.exists_elim fun g' => exists_intro_trans g' ?_)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl swap3)))

theorem wpOneStepStop_fupd_open {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E1 E2 : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} :
    iprop(|={E1, E2}=> wpOneStepStop prog stop childWp tid E2 rip
      (fun tn => iprop(|={E2, E1}=> Post tn)) always cpuPre) ⊢
      wpOneStepStop prog stop childWp tid E1 rip Post always cpuPre := by
  refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_mono fupd_frame_r .rfl).trans (fupd_frame_r.trans ((fupd_mono ?_).trans fupd_trans))
  refine (wpOneStepStop_apply_ms g tr).trans (fupd_mono (Iris.BI.or_mono .rfl (Iris.BI.sep_mono .rfl ?_)))
  refine Iris.BI.forall_mono fun os => Iris.BI.forall_mono fun ms' => Iris.BI.wand_mono .rfl (Iris.BI.later_mono
    (Iris.BI.wand_mono .rfl ((fupd_mono ?_).trans fupd_trans)))
  refine Iris.BI.exists_elim fun g' => ?_
  refine ((Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl fupd_frame_r).trans fupd_frame_l)).trans fupd_frame_l).trans ?_
  exact fupd_mono (exists_intro_trans g' .rfl)

theorem fupd_wpOneStepStop {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} :
    iprop(|={E, E}=> wpOneStepStop prog stop childWp tid E rip Post always cpuPre) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre :=
  (fupd_mono (wpOneStepStop_mono (fun _ _ _ => .rfl) (fun _ => fupd_intro))).trans
    wpOneStepStop_fupd_open

theorem wpStop_fupd {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} :
    iprop(|={E, E}=> wpStop (Extra := Extra) prog stop tid E rip always cpuPre) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  conv => lhs; rw [wpStop_unfold]
  conv => rhs; rw [wpStop_unfold]
  exact fupd_wpOneStepStop

theorem bupd_wpStop {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} :
    iprop(|==> wpStop (Extra := Extra) prog stop tid E rip always cpuPre) ⊢
      wpStop prog stop tid E rip always cpuPre :=
  bupd_fupd.trans wpStop_fupd

theorem wpStop_frame_r {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {R : X86MtIPropFor Extra} :
    iprop(wpStop (Extra := Extra) prog stop tid E rip always cpuPre ∗ R) ⊢
      wpStop prog stop tid E rip always cpuPre :=
  Iris.BI.sep_elim_left

theorem wpStop_bind_step {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} :
    iprop(wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E rip Post always cpuPre ∗
          (∀ tn, Post tn -∗ threadContOf (wpStopCarrier prog stop always cpuPre) tid E tn)) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  conv => rhs; rw [wpStop_unfold]
  unfold wpPreStop
  refine wpOneStepStop_frame_r.trans (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  exact (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim tn)).trans
    (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

theorem wpStop_mono_mask {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E1 E2 : CoPset} {rip : BitVec 64}
    (hsub : E1 ⊆ E2) :
    wpStop (Extra := Extra) prog stop tid E1 rip always cpuPre ⊢
      wpStop prog stop tid E2 rip always cpuPre := by
  let IH : X86MtIPropFor Extra :=
    iprop(∀ (t : Tid) (e1 e2 : CoPset) (r : BitVec 64),
      ⌜e1 ⊆ e2⌝ -∗ wpStop prog stop t e1 r always cpuPre -∗ wpStop prog stop t e2 r always cpuPre)
  have hall : (iprop(emp) : X86MtIPropFor Extra) ⊢ iprop(□ IH) := by
    refine mt_loeb_pers ?_
    refine Iris.BI.forall_intro fun t => Iris.BI.forall_intro fun e1 =>
      Iris.BI.forall_intro fun e2 => Iris.BI.forall_intro fun r => ?_
    apply Iris.BI.wand_intro
    refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hsub' => ?_)
    apply Iris.BI.wand_intro
    conv => rhs; rw [wpStop_unfold]
    unfold wpPreStop
    have hopen :
        iprop(▷ □ IH ∗ wpStop prog stop t e1 r always cpuPre) ⊢
          iprop(|={e2, e1}=>
            ((wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) t e1 r
                (threadContOf (wpStopCarrier prog stop always cpuPre) t e1) always cpuPre ∗
              ▷ □ IH) ∗ |={e1, e2}=> emp)) := by
      have hunf : wpStop (Extra := Extra) prog stop t e1 r always cpuPre ⊢
          wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) t e1 r
            (threadContOf (wpStopCarrier prog stop always cpuPre) t e1) always cpuPre := by
        conv => lhs; rw [wpStop_unfold]
        exact .rfl
      refine (Iris.BI.sep_mono .rfl hunf).trans (Iris.BI.sep_comm.mp.trans ?_)
      exact Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono .rfl (fupd_mask_subseteq hsub')).trans fupd_frame_l)
    refine hopen.trans ((fupd_mono ?_).trans wpOneStepStop_fupd_open)
    refine (Iris.BI.sep_mono wpOneStepStop_later_frame_r .rfl).trans
      (wpOneStepStop_frame_r.trans (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
    have happly_tn :
        iprop(threadContOf (wpStopCarrier prog stop always cpuPre) t e1 tn ∗ □ IH) ⊢
          threadContOf (wpStopCarrier prog stop always cpuPre) t e2 tn := by
      cases tn with
      | exited => exact Iris.BI.sep_elim_left
      | running rip' =>
        have helim : iprop(□ IH) ⊢
            iprop(wpStop prog stop t e1 rip' always cpuPre -∗ wpStop prog stop t e2 rip' always cpuPre) := by
          refine Iris.BI.intuitionistically_elim.trans ?_
          refine ((Iris.BI.forall_elim t).trans ((Iris.BI.forall_elim e1).trans
            ((Iris.BI.forall_elim e2).trans (Iris.BI.forall_elim rip')))).trans ?_
          exact Iris.BI.sep_emp.mpr.trans
            ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hsub')).trans (Iris.BI.wand_elim .rfl))
        exact (Iris.BI.sep_mono .rfl helim).trans (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))
      | blocked rip' rb' =>
        refine Iris.BI.forall_intro fun rcx' => Iris.BI.forall_intro fun r11' => ?_
        apply Iris.BI.wand_intro
        refine swap3.trans ?_
        refine (Iris.BI.sep_mono
          ((Iris.BI.sep_mono ((Iris.BI.forall_elim rcx').trans (Iris.BI.forall_elim r11')) .rfl).trans
            (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
        have helim : iprop(□ IH) ⊢
            iprop(wpStop prog stop t e1 rip' always cpuPre -∗ wpStop prog stop t e2 rip' always cpuPre) := by
          refine Iris.BI.intuitionistically_elim.trans ?_
          refine ((Iris.BI.forall_elim t).trans ((Iris.BI.forall_elim e1).trans
            ((Iris.BI.forall_elim e2).trans (Iris.BI.forall_elim rip')))).trans ?_
          exact Iris.BI.sep_emp.mpr.trans
            ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hsub')).trans (Iris.BI.wand_elim .rfl))
        exact (Iris.BI.sep_mono .rfl helim).trans (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono happly_tn .rfl).trans
      (Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp)))
  have h1 := hall.trans (Iris.BI.intuitionistically_elim.trans
    ((Iris.BI.forall_elim tid).trans ((Iris.BI.forall_elim E1).trans
      ((Iris.BI.forall_elim E2).trans (Iris.BI.forall_elim rip)))))
  have h2 : (iprop(emp) : X86MtIPropFor Extra) ⊢
      iprop(wpStop prog stop tid E1 rip always cpuPre -∗ wpStop prog stop tid E2 rip always cpuPre) :=
    Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono h1 (Iris.BI.pure_intro hsub)).trans (Iris.BI.wand_elim .rfl))
  exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpStop_mono_stop {Extra : ExtraGF}
    {prog : X86.Program} {stop1 stop2 always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hstop : ∀ ms tr, stop1 ms tr → stop2 ms tr)
    (tid : Tid) (E : CoPset) (rip : BitVec 64) :
    wpStop (Extra := Extra) prog stop1 tid E rip always cpuPre ⊢
      wpStop prog stop2 tid E rip always cpuPre := by
  let IH : X86MtIPropFor Extra :=
    iprop(∀ t e r, wpStop prog stop1 t e r always cpuPre -∗ wpStop prog stop2 t e r always cpuPre)
  have hall : (iprop(emp) : X86MtIPropFor Extra) ⊢ iprop(□ IH) := by
    refine mt_loeb_pers ?_
    refine Iris.BI.forall_intro fun t => Iris.BI.forall_intro fun mask => Iris.BI.forall_intro fun r => ?_
    apply Iris.BI.wand_intro
    conv => rhs; rw [wpStop_unfold]
    unfold wpPreStop wpOneStepStop
    refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    cases hge : g.shared.groupExit with
    | some st =>
      refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_intro
      refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
      refine sep_pure_intro_l (Or.inl (by simp [hge])) ?_
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
      exact Iris.BI.sep_comm.mp.trans
        (sep_pure_elim_l fun ⟨_, hstep⟩ => False.elim (mtStep_not_of_groupExit hge hstep))
    | none =>
      have hsi_eq : MtStateInterpStop (Extra := Extra) prog stop2 g tr always cpuPre ⊢
          MtStateInterpStop prog stop1 g tr always cpuPre := by
        unfold MtStateInterpStop
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun _ =>
            Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, GhostMtState.shared] at hge ⊢; simp [hge])) .rfl))))
      have hsi_fwd : ∀ g' tr',
          MtStateInterpStop (Extra := Extra) prog stop1 g' tr' always cpuPre ⊢
            MtStateInterpStop prog stop2 g' tr' always cpuPre := fun g' tr' => by
        unfold MtStateInterpStop
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun h =>
            h.elim Or.inl (fun hs => Or.inr (hstop g'.ms tr' hs))) .rfl))))
      have hpre :
          iprop(((▷ □ IH ∗ wpStop prog stop1 t mask r always cpuPre) ∗
                 MtStateInterpStop prog stop2 g tr always cpuPre) ∗
                ⌜∀ ts, g.threads t = some ts → ts.status = .Running → ts.rip = r ∧ ts.futexWait = none⌝) ⊢
            iprop(((wpStop prog stop1 t mask r always cpuPre ∗
                    MtStateInterpStop prog stop1 g tr always cpuPre) ∗
                   ⌜∀ ts, g.threads t = some ts → ts.status = .Running → ts.rip = r ∧ ts.futexWait = none⌝) ∗
                  ▷ □ IH) :=
        ((Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp hsi_eq) .rfl).trans
          (Iris.BI.sep_mono swap3 .rfl)).trans swap3
      refine hpre.trans ?_
      have hunf :
          iprop((wpStop prog stop1 t mask r always cpuPre ∗
                 MtStateInterpStop prog stop1 g tr always cpuPre) ∗
                ⌜∀ ts, g.threads t = some ts → ts.status = .Running → ts.rip = r ∧ ts.futexWait = none⌝) ⊢
            |={mask, ∅}=> (
              ⌜stop1 g.ms tr⌝ ∨
              (⌜ThreadCanStepOrDone prog g t⌝ ∗
               ∀ (os : Tid) (ms' : MtState),
                 ⌜(∃ ts, g.lthreads t = some (os, ts) ∧ ts.status = .Running ∧ ts.futexWait = none) ∧
                   MtStep prog g.ms os ms'⌝ -∗
                 ▷ ((£ 1 : X86MtIPropFor Extra) -∗
                   |={∅, mask}=> (
                     ∃ g' : GhostMtState,
                       ⌜g'.ms = ms' ∧ GhostStepCompat g g' t⌝ ∗
                       MtStateInterpStop prog stop1 g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                       threadCont (wpStopCarrier prog stop1 always cpuPre) g' t mask ∗
                       wokenRegsPool g g' t (g.nextTid - 1) ∗
                       (if g'.nextTid > g.nextTid then
                         threadCont (wpStopCarrier prog stop1 always cpuPre) g' g.nextTid ⊤
                        else emp))))) := by
        conv => lhs; rw [wpStop_unfold]
        exact wpOneStepStop_apply_ms g tr
      refine (Iris.BI.sep_mono hunf .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
      refine sep_or_distrib_l.trans (Iris.BI.or_mono
        (Iris.BI.sep_elim_left.trans (Iris.BI.pure_mono (hstop g.ms tr))) ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
      refine swap3.trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim
        ((Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'))) .rfl).trans ?_
      refine Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono (Iris.BI.wand_intro ?_))
      refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_)))
      refine sep_exists_pull_l.trans (Iris.BI.exists_elim fun g' => Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g'))
      have hcont_apply : ∀ tid' E',
          iprop(threadCont (wpStopCarrier prog stop1 always cpuPre) g' tid' E' ∗ □ IH) ⊢
            threadCont (wpStopCarrier prog stop2 always cpuPre) g' tid' E' := fun tid' E' => by
        unfold threadCont threadContOf
        cases threadNext g' tid' with
        | exited => exact Iris.BI.sep_elim_left
        | running rip' =>
          refine (Iris.BI.sep_mono .rfl (Iris.BI.intuitionistically_elim.trans
            ((Iris.BI.forall_elim tid').trans ((Iris.BI.forall_elim E').trans (Iris.BI.forall_elim rip'))))).trans ?_
          exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
        | blocked rip' rb' =>
          refine Iris.BI.forall_intro fun rcx' => Iris.BI.forall_intro fun r11' => Iris.BI.wand_intro ?_
          refine swap3.trans ?_
          refine (Iris.BI.sep_mono
            ((Iris.BI.sep_mono ((Iris.BI.forall_elim rcx').trans (Iris.BI.forall_elim r11')) .rfl).trans
              (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
          refine (Iris.BI.sep_mono .rfl (Iris.BI.intuitionistically_elim.trans
            ((Iris.BI.forall_elim tid').trans ((Iris.BI.forall_elim E').trans (Iris.BI.forall_elim rip'))))).trans ?_
          exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
      have hdup : iprop(□ IH) ⊢ iprop(□ IH ∗ □ IH) := Iris.BI.intuitionistically_sep_idem.mpr
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine (Iris.BI.sep_mono .rfl hdup).trans ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono (hsi_fwd g' _) ?_)
      refine sep_re4.trans (Iris.BI.sep_mono (hcont_apply t mask) ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      split
      · exact hcont_apply g.nextTid ⊤
      · exact Iris.BI.sep_elim_left
  have h1 := hall.trans (Iris.BI.intuitionistically_elim.trans
    ((Iris.BI.forall_elim tid).trans ((Iris.BI.forall_elim E).trans (Iris.BI.forall_elim rip))))
  exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono h1 .rfl).trans (Iris.BI.wand_elim .rfl))

/-- Open an arbitrary impredicative Iris invariant `inv N I` (`N.mask ⊆ E`) around a single atomic
    step (`wpOneStepStop`), exposing `▷ I`. -/
theorem wpOneStepStop_inv {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {N : Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗
      (▷ I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(▷ I ∗ Post tn)) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre := by
  refine ((Iris.BI.sep_mono (inv_open N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepStop_fupd_open
  have h1 :
      iprop((▷ I ∗ (▷ I -∗ |={E \ N.mask, E}=> emp)) ∗
            (▷ I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
              (fun tn => iprop(▷ I ∗ Post tn)) always cpuPre)) ⊢
        iprop(wpOneStepStop prog stop childWp tid (E \ N.mask) rip
                (fun tn => iprop(▷ I ∗ Post tn)) always cpuPre ∗
              (▷ I -∗ |={E \ N.mask, E}=> emp)) :=
    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp))
  refine h1.trans (wpOneStepStop_frame_r.trans (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  have h2 :
      iprop((▷ I ∗ Post tn) ∗ (▷ I -∗ |={E \ N.mask, E}=> emp)) ⊢
        iprop((|={E \ N.mask, E}=> emp) ∗ Post tn) :=
    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp))
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open a timeless Iris invariant `inv N I` (`N.mask ⊆ E`) around `wpOneStepStop`. -/
theorem wpOneStepStop_inv_timeless {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {N : Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} [Timeless I] {Post : ThreadNext → X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(I ∗ Post tn)) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre := by
  refine ((Iris.BI.sep_mono (inv_open_timeless N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepStop_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N.mask, E}=> emp)) ∗
            (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
              (fun tn => iprop(I ∗ Post tn)) always cpuPre)) ⊢
        iprop(wpOneStepStop prog stop childWp tid (E \ N.mask) rip
                (fun tn => iprop(I ∗ Post tn)) always cpuPre ∗
              (I -∗ |={E \ N.mask, E}=> emp)) :=
    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp))
  refine h1.trans (wpOneStepStop_frame_r.trans (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N.mask, E}=> emp)) ⊢
        iprop((|={E \ N.mask, E}=> emp) ∗ Post tn) :=
    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp))
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open an arbitrary (possibly non-timeless) impredicative Iris invariant `inv N I` (`N.mask ⊆ E`)
    around `wpOneStepStop` by spending one later credit `£ 1`. -/
theorem wpOneStepStop_inv_lc {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {N : Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗
      (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(I ∗ Post tn)) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre := by
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine ((Iris.BI.sep_mono (inv_open_lc N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepStop_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N.mask, E}=> emp)) ∗
            (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
              (fun tn => iprop(I ∗ Post tn)) always cpuPre)) ⊢
        iprop(wpOneStepStop prog stop childWp tid (E \ N.mask) rip
                (fun tn => iprop(I ∗ Post tn)) always cpuPre ∗
              (I -∗ |={E \ N.mask, E}=> emp)) :=
    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp))
  refine h1.trans (wpOneStepStop_frame_r.trans (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N.mask, E}=> emp)) ⊢
        iprop((|={E \ N.mask, E}=> emp) ∗ Post tn) :=
    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp))
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open an arbitrary impredicative invariant `inv N I` (`N.mask ⊆ E`) inside `wpStop` using `£ 1`. -/
theorem wpStop_inv_open_lc {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗
      (I -∗ wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid (E \ N.mask) rip
        (fun tn => iprop(I ∗ threadContOf (wpStopCarrier prog stop always cpuPre) tid E tn))
        always cpuPre)) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  conv => rhs; rw [wpStop_unfold]
  exact wpOneStepStop_inv_lc hsub

/-- Open a timeless invariant `inv N I` (`N.mask ⊆ E`) inside `wpStop`. -/
theorem wpStop_inv_open_timeless {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} [Timeless I]
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid (E \ N.mask) rip
        (fun tn => iprop(I ∗ threadContOf (wpStopCarrier prog stop always cpuPre) tid E tn))
        always cpuPre)) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  conv => rhs; rw [wpStop_unfold]
  exact wpOneStepStop_inv_timeless hsub

/-! ## 5. Primitive Stepping Rules (`run`, `exit`, `groupExit`, `block`, `spawn`) -/

/-- Shared skeleton eliminating the vacuous non-runnable cases (`groupExit = some _`,
    `threads tid = none`, `ts.status ≠ .Running`) and extracting `MtStateWf`, `always`,
    and the runnable thread `ts` before delegating the live step to the caller. -/
private theorem wpStop_step_dispatch {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {P : X86MtIPropFor Extra}
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g →
      always g.ms tr →
      g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.rip = rip →
      ts.futexWait = none →
      iprop(P ∗
            ownMtStateAuth (Extra := Extra) g ∗
            ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        |={E, ∅}=> (
          ⌜∃ ms', MtStep prog g.ms os ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtStep prog g.ms os ms'⌝ -∗
            ▷ ((£ 1 : X86MtIPropFor Extra) -∗
              |={∅, E}=> (
                ∃ g' : GhostMtState,
                  ⌜g'.ms = ms' ∧ GhostStepCompat g g' tid⌝ ∗
                  MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
                  threadCont (wpStopCarrier prog stop always cpuPre) g' tid E ∗
                  wokenRegsPool g g' tid (g.nextTid - 1) ∗
                  (if g'.nextTid > g.nextTid then
                    threadCont (wpStopCarrier prog stop always cpuPre) g' g.nextTid ⊤
                   else emp))))) :
    P ⊢ wpStop prog stop tid E rip always cpuPre := by
  conv => rhs; rw [wpStop_unfold]
  unfold wpPreStop wpOneStepStop
  refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  cases hge : g.shared.groupExit with
  | some st =>
    refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_intro
    refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
    refine sep_pure_intro_l (Or.inl (by simp [hge])) ?_
    refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
    exact Iris.BI.sep_comm.mp.trans
      (sep_pure_elim_l fun ⟨_, hstep⟩ => False.elim (mtStep_not_of_groupExit hge hstep))
  | none =>
    cases hl : g.lthreads tid with
    | none =>
      refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_intro
      refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
      refine sep_pure_intro_l (Or.inr (by simp [hl])) ?_
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
      exact Iris.BI.sep_comm.mp.trans
        (sep_pure_elim_l fun ⟨⟨_, hsome, _, _⟩, _⟩ => by cases hsome)
    | some p =>
      rcases p with ⟨os, ts⟩
      by_cases hrun : ts.status = .Running
      · refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hguard => ?_)
        have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
        have ⟨hrip, hfw⟩ := hguard ts hts hrun
        unfold MtStateInterpStop
        simp only [hge, Option.isNone_none, ↓reduceIte]
        have hpull :
            iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
                  ⌜MtStateWf cpuPre g⌝ ∗ ⌜always g.ms tr⌝ ∗
                  ⌜g.procStatus = .Running ∨ stop g.ms tr⌝ ∗ blockedRegsPool g (g.nextTid - 1)) ⊢
              iprop(⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗
                (P ∗ ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
                 blockedRegsPool g (g.nextTid - 1))) := by
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono
              ((Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans Iris.BI.pure_and.mp)
              Iris.BI.sep_elim_right))))).trans ?_
          calc iprop(P ∗ ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
                     ⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗ blockedRegsPool g (g.nextTid - 1))
              ⊢ iprop(P ∗ ownMtStateAuth g ∗ ⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗
                      ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
                  ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))
            _ ⊢ iprop(P ∗ ⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗ ownMtStateAuth g ∗
                      ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
                  ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
            _ ⊢ iprop(⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗ P ∗ ownMtStateAuth g ∗
                      ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)) :=
                Iris.BI.sep_assoc.mpr.trans
                  ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
        refine hpull.trans (sep_pure_elim_l fun ⟨hwf, halw⟩ => ?_)
        refine (h g tr os ts hwf halw hge hl hrun hrip hfw).trans (fupd_mono ?_)
        refine Iris.BI.Entails.trans (Iris.BI.sep_mono
          (Iris.BI.pure_mono fun hp => Or.inr (by simp [hl, hp])) ?_) Iris.BI.or_intro_r
        refine Iris.BI.forall_intro fun os' => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
        refine Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨⟨_, hl', _, _⟩, hstep⟩ => ?_)
        cases hl'
        exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (Iris.BI.forall_elim ms')
          (Iris.BI.pure_intro hstep))).trans (Iris.BI.wand_elim .rfl)
      · refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_intro
        refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
        have hnotrun : ts.isRunnable = false := by
          simp [ThreadState.isRunnable, execStatus_beq_running_false hrun]
        refine sep_pure_intro_l (Or.inr (by simp [hl, hnotrun])) ?_
        refine Iris.BI.forall_intro fun os' => Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
        exact Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨⟨ts', hl', hrun', _⟩, _⟩ => by
          cases hl'; exact False.elim (hrun hrun'))

/-- Step a running thread `tid` at `rip` to a running post-state at `ts'.rip` (no spawn, no wake,
    no block, no exit), delivering `£ 1` directly into the post-step fancy update. -/
theorem wpStop_step_run_lc {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {P : X86MtIPropFor Extra}
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g →
      always g.ms tr →
      g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.rip = rip →
      ts.futexWait = none →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ P) ⊢
        |={E, ∅}=> (
          ⌜∃ ms', MtStep prog g.ms os ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtStep prog g.ms os ms'⌝ -∗
            ▷ ((£ 1 : X86MtIPropFor Extra) -∗
              |={∅, E}=>
                ∃ (g' : GhostMtState) (ts' : ThreadState),
                  ⌜g'.ms = ms' ∧
                   g'.shared.groupExit = none ∧
                   g'.nextTid = g.nextTid ∧
                   g'.threads tid = some ts' ∧
                   ts'.status = .Running ∧
                   ts'.futexWait = none ∧
                   (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
                     g'.threads t = g.threads t) ∧
                   MtStateWf cpuPre g' ∧
                   always g'.ms (tr ++ mtStepEffects prog g.ms os ms')⌝ ∗
                  ownMtStateAuth g' ∗
                  wpStop prog stop tid E ts'.rip always cpuPre))) :
    P ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine wpStop_step_dispatch fun g tr os ts hwf halw hge hl hrun hrip hfw => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hre :
      iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop((ownMtStateAuth g ∗ P) ∗
              (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) :=
    Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
  refine hre.trans ((Iris.BI.sep_mono (h g tr os ts hwf halw hge hl hrun hrip hfw) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim
    (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) ms')) .rfl).trans ?_)
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine (Iris.BI.sep_mono (Iris.BI.exists_elim fun g' => Iris.BI.exists_elim fun ts' =>
    Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g')
  refine Iris.BI.sep_assoc.mp.trans
    (sep_pure_elim_l fun ⟨hms', hge', hnt', hts', hrun', hfw', hoth, hwf', halw'⟩ => ?_)
  have hcompat : GhostStepCompat g g' tid :=
    ⟨Or.inl hnt', fun t hne hlt => Or.inl (by
      by_cases ht0 : t = 0
      · subst ht0; rw [hwf.2.2.1, hwf'.2.2.1]
      · exact hoth t (Nat.pos_of_ne_zero ht0) (Nat.le_sub_one_of_lt hlt) hne)⟩
  have hmt' : mtIsMultiThreaded g' = mtIsMultiThreaded g := by simp [mtIsMultiThreaded, hnt']
  have hblk' : blockedRegsPool (Extra := Extra) g' (g'.nextTid - 1) =
      blockedRegsPool g (g.nextTid - 1) := by
    rw [hnt']
    refine blockedRegsPool_congr fun t ht1 htk => ?_
    rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
    by_cases ht : t = tid
    · subst ht; simp [hts, hts', hfw, hfw']
    · rw [hoth t ht1 htk ht]
  have htc' : threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' tid E =
      wpStop prog stop tid E ts'.rip always cpuPre := by
    rw [threadCont_eq, threadNext_eq]
    simp [hge', hts', hrun', execStatus_beq_running, hfw', threadContOf_running, wpStop]
  have hngt : ¬ (g'.nextTid > g.nextTid) := by rw [hnt']; exact Nat.lt_irrefl _
  rw [htc', ite_eq_right (fun hc => absurd hc hngt)]
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) g' ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre := by
    have h0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (always := always) (cpuPre := cpuPre) (tr := tr ++ mtStepEffects prog g.ms os ms')
      hwf' halw' (Or.inl ((mtStateWf_procStatus_running_iff hwf').mpr hge'))
    simpa only [hge', Option.isNone_none, ↓reduceIte, hmt', hblk'] using h0
  refine sep_pure_intro_l ⟨hms', hcompat⟩ ?_
  calc iprop((ownMtStateAuth g' ∗ wpStop prog stop tid E ts'.rip always cpuPre) ∗
             (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
      ⊢ iprop((ownMtStateAuth g' ∗ (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) ∗
              wpStop prog stop tid E ts'.rip always cpuPre) := swap3
    _ ⊢ iprop(MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
              wpStop prog stop tid E ts'.rip always cpuPre) := Iris.BI.sep_mono hsi' .rfl
    _ ⊢ iprop(MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre ∗
              wpStop prog stop tid E ts'.rip always cpuPre ∗
              wokenRegsPool g g' tid (g.nextTid - 1) ∗ emp) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_same_other hoth) .rfl))))

/-- Step a thread `tid` to clean thread termination (`ts'.status ≠ .Running`, e.g. `SYS_exit`),
    covering both non-last exit (`groupExit = none`) and last-thread exit (`groupExit = some st`
    satisfying `stop`). -/
theorem wpStop_step_exit {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {P : X86MtIPropFor Extra}
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g →
      always g.ms tr →
      g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.rip = rip →
      ts.futexWait = none →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ P) ⊢
        |={E, ∅}=> (
          ⌜∃ ms', MtStep prog g.ms os ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtStep prog g.ms os ms'⌝ -∗
            ▷ ((£ 1 : X86MtIPropFor Extra) -∗
              |={∅, E}=>
                ∃ (g' : GhostMtState) (ts' : ThreadState),
                  ⌜g'.ms = ms' ∧
                   g'.nextTid = g.nextTid ∧
                   g'.threads tid = some ts' ∧
                   ts'.status ≠ .Running ∧
                   ts'.futexWait = none ∧
                   (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
                     g'.threads t = g.threads t) ∧
                   MtStateWf cpuPre g' ∧
                   always g'.ms (tr ++ mtStepEffects prog g.ms os ms') ∧
                   (g'.procStatus = .Running ∨ stop g'.ms (tr ++ mtStepEffects prog g.ms os ms'))⌝ ∗
                  ownMtStateAuth g'))) :
    P ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine wpStop_step_dispatch fun g tr os ts hwf halw hge hl hrun hrip hfw => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hre :
      iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop((ownMtStateAuth g ∗ P) ∗
              (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) :=
    Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
  refine hre.trans ((Iris.BI.sep_mono (h g tr os ts hwf halw hge hl hrun hrip hfw) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim
    (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) ms')) .rfl).trans ?_)
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine (Iris.BI.sep_mono (Iris.BI.exists_elim fun g' => Iris.BI.exists_elim fun ts' =>
    Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g')
  refine Iris.BI.sep_assoc.mp.trans
    (sep_pure_elim_l fun ⟨hms', hnt', hts', hnr', hfw', hoth, hwf', halw', hstop'⟩ => ?_)
  have hcompat : GhostStepCompat g g' tid :=
    ⟨Or.inl hnt', fun t hne hlt => Or.inl (by
      by_cases ht0 : t = 0
      · subst ht0; rw [hwf.2.2.1, hwf'.2.2.1]
      · exact hoth t (Nat.pos_of_ne_zero ht0) (Nat.le_sub_one_of_lt hlt) hne)⟩
  have hmt' : mtIsMultiThreaded g' = mtIsMultiThreaded g := by simp [mtIsMultiThreaded, hnt']
  have hblk' : blockedRegsPool (Extra := Extra) g' (g'.nextTid - 1) =
      blockedRegsPool g (g.nextTid - 1) := by
    rw [hnt']
    refine blockedRegsPool_congr fun t ht1 htk => ?_
    rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
    by_cases ht : t = tid
    · subst ht; simp [hts, hts', hfw, hfw']
    · rw [hoth t ht1 htk ht]
  have htc' : threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' tid E = iprop(emp) := by
    rw [threadCont_eq, threadNext_eq]
    have hbeq : (ts'.status == .Running) = false := execStatus_beq_running_false hnr'
    cases hge' : g'.shared.groupExit <;> simp [hts', hbeq, threadContOf_exited]
  have hngt : ¬ (g'.nextTid > g.nextTid) := by rw [hnt']; exact Nat.lt_irrefl _
  rw [htc', ite_eq_right (fun hc => absurd hc hngt)]
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) g' ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre := by
    have h0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (always := always) (cpuPre := cpuPre) (tr := tr ++ mtStepEffects prog g.ms os ms')
      hwf' halw' hstop'
    rw [hmt'] at h0
    refine Iris.BI.Entails.trans ?_ h0
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
    cases g'.shared.groupExit with
    | none => simp [hblk']
    | some _ => simp; exact Iris.BI.Affine.affine
  refine sep_pure_intro_l ⟨hms', hcompat⟩ (hsi'.trans ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
    (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_same_other hoth) .rfl)))))

/-- Step a thread `tid` to whole-process termination (`g'.shared.groupExit = some st` satisfying
    `stop`, e.g. `SYS_exit_group` or OOM). -/
theorem wpStop_step_groupExit {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {P : X86MtIPropFor Extra}
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g →
      always g.ms tr →
      g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.rip = rip →
      ts.futexWait = none →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ P) ⊢
        |={E, ∅}=> (
          ⌜∃ ms', MtStep prog g.ms os ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtStep prog g.ms os ms'⌝ -∗
            ▷ ((£ 1 : X86MtIPropFor Extra) -∗
              |={∅, E}=>
                ∃ g' : GhostMtState,
                  ⌜g'.ms = ms' ∧
                   g'.shared.groupExit.isSome = true ∧
                   g'.nextTid = g.nextTid ∧
                   (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
                     g'.threads t = g.threads t) ∧
                   MtStateWf cpuPre g' ∧
                   always g'.ms (tr ++ mtStepEffects prog g.ms os ms') ∧
                   stop g'.ms (tr ++ mtStepEffects prog g.ms os ms')⌝ ∗
                  ownMtStateAuth g'))) :
    P ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine wpStop_step_dispatch fun g tr os ts hwf halw hge hl hrun hrip hfw => ?_
  have hre :
      iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop((ownMtStateAuth g ∗ P) ∗ ownSpawnAuth (mtIsMultiThreaded g)) :=
    Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp Iris.BI.sep_elim_left)
  refine hre.trans ((Iris.BI.sep_mono (h g tr os ts hwf halw hge hl hrun hrip hfw) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim
    (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) ms')) .rfl).trans ?_)
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine (Iris.BI.sep_mono (Iris.BI.exists_elim fun g' => Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g')
  refine Iris.BI.sep_assoc.mp.trans (sep_pure_elim_l fun ⟨hms', hge', hnt', hoth, hwf', halw', hstop'⟩ => ?_)
  have hcompat : GhostStepCompat g g' tid :=
    ⟨Or.inl hnt', fun t hne hlt => Or.inl (by
      by_cases ht0 : t = 0
      · subst ht0; rw [hwf.2.2.1, hwf'.2.2.1]
      · exact hoth t (Nat.pos_of_ne_zero ht0) (Nat.le_sub_one_of_lt hlt) hne)⟩
  have hmt' : mtIsMultiThreaded g' = mtIsMultiThreaded g := by simp [mtIsMultiThreaded, hnt']
  have hnone' : g'.shared.groupExit.isNone = false := by
    cases h : g'.shared.groupExit <;> simp [h] at hge' ⊢
  have htc' : threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' tid E = iprop(emp) := by
    rw [threadCont_eq, threadNext_eq]; simp [hge', threadContOf_exited]
  have hngt : ¬ (g'.nextTid > g.nextTid) := by rw [hnt']; exact Nat.lt_irrefl _
  rw [htc', ite_eq_right (fun hc => absurd hc hngt)]
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) g' ∗ ownSpawnAuth (mtIsMultiThreaded g)) ⊢
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre := by
    have h0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (always := always) (cpuPre := cpuPre) (tr := tr ++ mtStepEffects prog g.ms os ms')
      hwf' halw' (Or.inr hstop')
    rw [hmt', hnone'] at h0
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    exact (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr).trans h0
  refine sep_pure_intro_l ⟨hms', hcompat⟩ (hsi'.trans ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
    (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_same_other hoth) .rfl)))))

/-- Step a thread `tid` into `FUTEX_WAIT` blocking (`ts'.futexWait = some uaddr`): deposits
    `regsOwnAt tid (x86RegsOfThread ts')` into `blockedRegsPool` and supplies the post-wake
    continuation wand quantified over arbitrary `RCX`/`R11` havoc. -/
theorem wpStop_step_block {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {P : X86MtIPropFor Extra}
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g →
      always g.ms tr →
      g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.rip = rip →
      ts.futexWait = none →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ P) ⊢
        |={E, ∅}=> (
          ⌜∃ ms', MtStep prog g.ms os ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtStep prog g.ms os ms'⌝ -∗
            ▷ ((£ 1 : X86MtIPropFor Extra) -∗
              |={∅, E}=>
                ∃ (g' : GhostMtState) (ts' : ThreadState) (uaddr : BitVec 64),
                  ⌜g'.ms = ms' ∧
                   g'.shared.groupExit = none ∧
                   g'.nextTid = g.nextTid ∧
                   g'.threads tid = some ts' ∧
                   ts'.status = .Running ∧
                   ts'.futexWait = some uaddr ∧
                   (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
                     g'.threads t = g.threads t) ∧
                   MtStateWf cpuPre g' ∧
                   always g'.ms (tr ++ mtStepEffects prog g.ms os ms')⌝ ∗
                  ownMtStateAuth g' ∗
                  regsOwnAt tid (x86RegsOfThread ts') ∗
                  (∀ (rcx' r11' : BitVec 64),
                    regsOwnAt tid (wakeRegs (x86RegsOfThread ts') rcx' r11') -∗
                      wpStop prog stop tid E ts'.rip always cpuPre)))) :
    P ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine wpStop_step_dispatch fun g tr os ts hwf halw hge hl hrun hrip hfw => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have ⟨hlo, hlt⟩ := mtStateWf_tid_bounds hwf hts
  have hle_next : tid ≤ g.nextTid - 1 := Nat.le_sub_one_of_lt hlt
  have hre :
      iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop((ownMtStateAuth g ∗ P) ∗
              (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) :=
    Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
  refine hre.trans ((Iris.BI.sep_mono (h g tr os ts hwf halw hge hl hrun hrip hfw) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim
    (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) ms')) .rfl).trans ?_)
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine (Iris.BI.sep_mono (Iris.BI.exists_elim fun g' => Iris.BI.exists_elim fun ts' =>
    Iris.BI.exists_elim fun uaddr => Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g')
  refine Iris.BI.sep_assoc.mp.trans
    (sep_pure_elim_l fun ⟨hms', hge', hnt', hts', hrun', hfw', hoth, hwf', halw'⟩ => ?_)
  have hcompat : GhostStepCompat g g' tid :=
    ⟨Or.inl hnt', fun t hne hlt => Or.inl (by
      by_cases ht0 : t = 0
      · subst ht0; rw [hwf.2.2.1, hwf'.2.2.1]
      · exact hoth t (Nat.pos_of_ne_zero ht0) (Nat.le_sub_one_of_lt hlt) hne)⟩
  have hmt' : mtIsMultiThreaded g' = mtIsMultiThreaded g := by simp [mtIsMultiThreaded, hnt']
  have hblk_ins :
      iprop(blockedRegsPool (Extra := Extra) g (g.nextTid - 1) ∗ regsOwnAt tid (x86RegsOfThread ts')) ⊢
        blockedRegsPool g' (g'.nextTid - 1) := by
    rw [hnt']
    exact blockedRegsPool_insert_blocked hlo hle_next hts hfw hts' hrun' hfw' hoth
  have htc' : threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' tid E =
      iprop(∀ (rcx' r11' : BitVec 64),
        regsOwnAt tid (wakeRegs (x86RegsOfThread ts') rcx' r11') -∗
          wpStop prog stop tid E ts'.rip always cpuPre) := by
    rw [threadCont_eq, threadNext_eq]
    simp [hge', hts', hrun', execStatus_beq_running, hfw', threadContOf_blocked, wpStop]
  have hngt : ¬ (g'.nextTid > g.nextTid) := by rw [hnt']; exact Nat.lt_irrefl _
  rw [htc', ite_eq_right (fun hc => absurd hc hngt)]
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) g' ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g' (g'.nextTid - 1)) ⊢
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre := by
    have h0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (always := always) (cpuPre := cpuPre) (tr := tr ++ mtStepEffects prog g.ms os ms')
      hwf' halw' (Or.inl ((mtStateWf_procStatus_running_iff hwf').mpr hge'))
    simpa only [hge', Option.isNone_none, ↓reduceIte, hmt'] using h0
  have hshuf :
      iprop((ownMtStateAuth (Extra := Extra) g' ∗ regsOwnAt tid (x86RegsOfThread ts') ∗
              (∀ (rcx' r11' : BitVec 64),
                regsOwnAt tid (wakeRegs (x86RegsOfThread ts') rcx' r11') -∗
                  wpStop prog stop tid E ts'.rip always cpuPre)) ∗
            (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) ⊢
        iprop((ownMtStateAuth g' ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
               (blockedRegsPool g (g.nextTid - 1) ∗ regsOwnAt tid (x86RegsOfThread ts'))) ∗
              (∀ (rcx' r11' : BitVec 64),
                regsOwnAt tid (wakeRegs (x86RegsOfThread ts') rcx' r11') -∗
                  wpStop prog stop tid E ts'.rip always cpuPre)) := by
    calc iprop((ownMtStateAuth g' ∗ regsOwnAt tid (x86RegsOfThread ts') ∗ _) ∗
               (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1)))
        ⊢ iprop((ownMtStateAuth g' ∗ ownSpawnAuth (mtIsMultiThreaded g)) ∗
                ((regsOwnAt tid (x86RegsOfThread ts') ∗ _) ∗ blockedRegsPool g (g.nextTid - 1))) :=
          sep_re4
      _ ⊢ iprop((ownMtStateAuth g' ∗ ownSpawnAuth (mtIsMultiThreaded g)) ∗
                ((blockedRegsPool g (g.nextTid - 1) ∗ regsOwnAt tid (x86RegsOfThread ts')) ∗ _)) :=
          Iris.BI.sep_mono .rfl (swap3.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))
      _ ⊢ iprop(((ownMtStateAuth g' ∗ ownSpawnAuth (mtIsMultiThreaded g)) ∗
                 (blockedRegsPool g (g.nextTid - 1) ∗ regsOwnAt tid (x86RegsOfThread ts'))) ∗ _) :=
          Iris.BI.sep_assoc.mpr
      _ ⊢ iprop((ownMtStateAuth g' ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
                 (blockedRegsPool g (g.nextTid - 1) ∗ regsOwnAt tid (x86RegsOfThread ts'))) ∗ _) :=
          Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
  refine sep_pure_intro_l ⟨hms', hcompat⟩ (hshuf.trans ?_)
  refine (Iris.BI.sep_mono
    ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hblk_ins)).trans hsi') .rfl).trans ?_
  exact Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_same_other hoth) .rfl))))

/-- Step a thread `tid` through thread creation (`SYS_clone` succeeding with logical child TID
    `childTid = g.nextTid`, `g'.nextTid = g.nextTid + 1`), transferring `ownSpawnAuth` to `true`
    and supplying both the parent continuation `wpStop ... tid E ts'.rip` and the child obligation
    `wpStop ... childTid ⊤ childTs.rip`. -/
theorem wpStop_step_spawn {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} {P : X86MtIPropFor Extra}
    (h : ∀ (g : GhostMtState) (tr : List X86.Effect) (os : Tid) (ts : ThreadState),
      MtStateWf cpuPre g →
      always g.ms tr →
      g.shared.groupExit = none →
      g.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.rip = rip →
      ts.futexWait = none →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ P) ⊢
        |={E, ∅}=> (
          ⌜∃ ms', MtStep prog g.ms os ms'⌝ ∗
          ∀ ms' : MtState, ⌜MtStep prog g.ms os ms'⌝ -∗
            ▷ ((£ 1 : X86MtIPropFor Extra) -∗
              |={∅, E}=>
                ∃ (g' : GhostMtState) (ts' childTs : ThreadState),
                  ⌜g'.ms = ms' ∧
                   g'.shared.groupExit = none ∧
                   g'.nextTid = g.nextTid + 1 ∧
                   g'.threads tid = some ts' ∧
                   ts'.status = .Running ∧
                   ts'.futexWait = none ∧
                   g'.threads g.nextTid = some childTs ∧
                   childTs.status = .Running ∧
                   childTs.futexWait = none ∧
                   (∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid →
                     g'.threads t = g.threads t) ∧
                   MtStateWf cpuPre g' ∧
                   always g'.ms (tr ++ mtStepEffects prog g.ms os ms')⌝ ∗
                  ownMtStateAuth g' ∗
                  ownSpawnAuth true ∗
                  wpStop prog stop tid E ts'.rip always cpuPre ∗
                  wpStop prog stop g.nextTid ⊤ childTs.rip always cpuPre))) :
    P ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine wpStop_step_dispatch fun g tr os ts hwf halw hge hl hrun hrip hfw => ?_
  have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
  have hge2 : 2 ≤ g.nextTid := hwf.2.1
  have hre :
      iprop(P ∗ ownMtStateAuth (Extra := Extra) g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop((ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ P) ∗
              blockedRegsPool g (g.nextTid - 1)) := by
    calc iprop(P ∗ ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
               blockedRegsPool g (g.nextTid - 1))
        ⊢ iprop((P ∗ ownMtStateAuth g) ∗
                (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) :=
          Iris.BI.sep_assoc.mpr
      _ ⊢ iprop((ownMtStateAuth g ∗ P) ∗
                (ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))) :=
          Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
      _ ⊢ iprop(ownMtStateAuth g ∗ P ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
                blockedRegsPool g (g.nextTid - 1)) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop(ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ P ∗
                blockedRegsPool g (g.nextTid - 1)) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
            ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
      _ ⊢ iprop((ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗ P) ∗
                blockedRegsPool g (g.nextTid - 1)) :=
          (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
  refine hre.trans ((Iris.BI.sep_mono (h g tr os ts hwf halw hge hl hrun hrip hfw) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun ms' => Iris.BI.wand_intro ?_
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim
    (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) ms')) .rfl).trans ?_)
  refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
    (fupd_frame_r.trans (fupd_mono ?_)))
  refine (Iris.BI.sep_mono (Iris.BI.exists_elim fun g' => Iris.BI.exists_elim fun ts' =>
    Iris.BI.exists_elim fun childTs => Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g')
  refine Iris.BI.sep_assoc.mp.trans
    (sep_pure_elim_l fun ⟨hms', hge', hnt', hts', hrun', hfw', hchild, hcrun, hcfw, hoth, hwf', halw'⟩ => ?_)
  have hcompat : GhostStepCompat g g' tid :=
    ⟨Or.inr hnt', fun t hne hlt => Or.inl (by
      by_cases ht0 : t = 0
      · subst ht0; rw [hwf.2.2.1, hwf'.2.2.1]
      · exact hoth t (Nat.pos_of_ne_zero ht0) (Nat.le_sub_one_of_lt hlt) hne)⟩
  have hmt' : mtIsMultiThreaded g' = true := by
    simp only [mtIsMultiThreaded, mainTid, hnt', decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.add_le_add_right hge2 1)
  have hgt : g'.nextTid > g.nextTid := hnt' ▸ Nat.lt_succ_self g.nextTid
  have hpos1 : 1 ≤ g.nextTid := Nat.le_trans (by decide : 1 ≤ 2) hge2
  have htid_eq : (g.nextTid - 1) + 1 = g.nextTid := Nat.sub_add_cancel hpos1
  have hsub_eq : g'.nextTid - 1 = (g.nextTid - 1) + 1 := by
    rw [hnt', Nat.add_sub_cancel, htid_eq]
  have hblk' : blockedRegsPool (Extra := Extra) g (g.nextTid - 1) ⊢
      blockedRegsPool g' (g'.nextTid - 1) := by
    rw [hsub_eq, blockedRegsPool_succ, htid_eq]
    have hpool_eq : blockedRegsPool (Extra := Extra) g' (g.nextTid - 1) =
        blockedRegsPool g (g.nextTid - 1) := by
      refine blockedRegsPool_congr fun t ht1 htk => ?_
      rw [blockedRegOfThread_eq, blockedRegOfThread_eq]
      by_cases ht : t = tid
      · subst ht; simp [hts, hts', hfw, hfw']
      · rw [hoth t ht1 htk ht]
    have hchild_blk : blockedRegOfThread (Extra := Extra) g' g.nextTid = iprop(emp) := by
      rw [blockedRegOfThread_eq]; simp [hchild, hcfw]
    rw [hpool_eq, hchild_blk]
    exact Iris.BI.sep_emp.mpr
  have htc_p : threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' tid E =
      wpStop prog stop tid E ts'.rip always cpuPre := by
    rw [threadCont_eq, threadNext_eq]
    simp [hge', hts', hrun', execStatus_beq_running, hfw', threadContOf_running, wpStop]
  have htc_c : threadCont (wpStopCarrier (Extra := Extra) prog stop always cpuPre) g' g.nextTid ⊤ =
      wpStop prog stop g.nextTid ⊤ childTs.rip always cpuPre := by
    rw [threadCont_eq, threadNext_eq]
    simp [hge', hchild, hcrun, execStatus_beq_running, hcfw, threadContOf_running, wpStop]
  rw [htc_p]
  simp only [hgt, ↓reduceIte, htc_c]
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) g' ∗ ownSpawnAuth true ∗
            blockedRegsPool g' (g'.nextTid - 1)) ⊢
        MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog g.ms os ms') always cpuPre := by
    have h0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (always := always) (cpuPre := cpuPre) (tr := tr ++ mtStepEffects prog g.ms os ms')
      hwf' halw' (Or.inl ((mtStateWf_procStatus_running_iff hwf').mpr hge'))
    simpa only [hge', Option.isNone_none, ↓reduceIte, hmt'] using h0
  have hshuf :
      iprop((ownMtStateAuth (Extra := Extra) g' ∗ ownSpawnAuth true ∗
              wpStop prog stop tid E ts'.rip always cpuPre ∗
              wpStop prog stop g.nextTid ⊤ childTs.rip always cpuPre) ∗
            blockedRegsPool g (g.nextTid - 1)) ⊢
        iprop((ownMtStateAuth g' ∗ ownSpawnAuth true ∗ blockedRegsPool g (g.nextTid - 1)) ∗
              wpStop prog stop tid E ts'.rip always cpuPre ∗
              wpStop prog stop g.nextTid ⊤ childTs.rip always cpuPre) := by
    calc iprop((ownMtStateAuth g' ∗ ownSpawnAuth true ∗ _ ∗ _) ∗ blockedRegsPool g (g.nextTid - 1))
        ⊢ iprop(((ownMtStateAuth g' ∗ ownSpawnAuth true) ∗ (_ ∗ _)) ∗ blockedRegsPool g (g.nextTid - 1)) :=
          Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      _ ⊢ iprop(((ownMtStateAuth g' ∗ ownSpawnAuth true) ∗ blockedRegsPool g (g.nextTid - 1)) ∗ (_ ∗ _)) :=
          swap3
      _ ⊢ iprop((ownMtStateAuth g' ∗ ownSpawnAuth true ∗ blockedRegsPool g (g.nextTid - 1)) ∗ _ ∗ _) :=
          Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
  refine sep_pure_intro_l ⟨hms', hcompat⟩ (hshuf.trans ?_)
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hblk')).trans hsi') .rfl).trans ?_
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
  exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_same_other hoth) .rfl)

end X86.Concurrent
