/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Process.MtPhysMem

/-!
# Behavioral Refinement Logic & Adequacy (`ProofLib.Core.MtRefinement`)

- **Layer / Role**: Unified Iris behavioral refinement logic and adequacy (`ProofLib:Core`, untrusted;
  zero Iris in the TCB — final theorems target `Arm64.Process.ProcessRefines` and
  `Arm64.Process.ElfRefines` over `AsmCore.Process.Refinement`).
- **Purpose & Key Exports**:
  1. **Part 1 — Pure Operational Stutter-Bounded Forward Simulation (`processRefines_of_stutterSim`)**:
     Proves CompCert-style 5-case behavioral refinement (`ProcessRefines`: `.wrong`, `.terminates`,
     `.oom`, `.reacts`, `.diverges`) from a stutter-bounded simulation relation `StutterSimRel` and
     OS-trace prefix monotonicity `OsTracePrefixMono` (discharged for `Program.pureMem` via
     `osTracePrefixMono_pureMem`).
  2. **Part 2 — Iris `SpecState`-Coupled Refinement Program Logic & Adequacy**:
     Defines `MtRefStateInterpAt`, `MtRefStateInterp`, `wpOneStepRef`, `wpRefPre`, and the Banach
     GFP `wpRef` (polymorphic over `{Extra : Nat → Iris.GFunctor}`) with `▷` and `£ 1` later credits,
     exposes structural and stepping rules (`wpRef_unfold`, `wpRef_loeb`, `wpRef_fupd`,
     `bupd_wpRef`, `wpRef_inv_timeless`, `wpRef_inv_lc`, `wpRef_step_lockstep`,
     `wpRef_step_stutter`, `wpRef_step_pure_stutter`, `wpRef_step_pure_lockstep`,
     `wpRef_step_exit_group`, `wpRef_step_exit_group_lockstep`), and proves `refines_adequacy`,
     `elfRefines_adequacy`, `elfRefines_adequacy_fullState`, and their `Program.pureMem`
     specializations (`refines_adequacy_pureMem`, `elfRefines_adequacy_pureMem`,
     `elfRefines_adequacy_fullState_pureMem`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

/-! ## Part 1: Pure Operational Stutter-Bounded Forward Simulation → `ProcessRefines` -/

/-- One or more unlabeled `MtStepU prog` transitions (`ms1 →⁺ ms2`). -/
def MtStepsPlus (prog : Arm64.Program) (ms1 ms2 : MtState) : Prop :=
  ∃ ms', MtStepU prog ms1 ms' ∧ MtSteps prog ms' ms2

/-- Reflexive-transitive closure transitivity for `MtSteps`. -/
theorem mtSteps_trans {prog : Arm64.Program} {ms1 ms2 ms3 : MtState}
    (h1 : MtSteps prog ms1 ms2) (h2 : MtSteps prog ms2 ms3) :
    MtSteps prog ms1 ms3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- Every `MtStepsPlus` transition is an `MtSteps` transition. -/
theorem mtStepsPlus_to_steps {prog : Arm64.Program} {ms1 ms2 : MtState}
    (h : MtStepsPlus prog ms1 ms2) : MtSteps prog ms1 ms2 := by
  rcases h with ⟨ms', h1, h2⟩
  exact .step h1 h2

/-- A single `MtStepU` step yields `MtStepsPlus`. -/
theorem mtStepsPlus_single {prog : Arm64.Program} {ms1 ms2 : MtState}
    (h : MtStepU prog ms1 ms2) : MtStepsPlus prog ms1 ms2 :=
  ⟨ms2, h, .refl ms2⟩

/-- Transitivity of `MtStepsPlus`. -/
theorem mtStepsPlus_trans {prog : Arm64.Program} {ms1 ms2 ms3 : MtState}
    (h1 : MtStepsPlus prog ms1 ms2) (h2 : MtStepsPlus prog ms2 ms3) :
    MtStepsPlus prog ms1 ms3 := by
  rcases h1 with ⟨ms', hstep, hrest⟩
  exact ⟨ms', hstep, mtSteps_trans hrest (mtStepsPlus_to_steps h2)⟩

/-- Composing `MtSteps` followed by `MtStepsPlus` yields `MtStepsPlus`. -/
theorem mtStepsPlus_of_steps_plus {prog : Arm64.Program} {ms1 ms2 ms3 : MtState}
    (h1 : MtSteps prog ms1 ms2) (h2 : MtStepsPlus prog ms2 ms3) :
    MtStepsPlus prog ms1 ms3 := by
  cases h1 with
  | refl => exact h2
  | step hs hrest => exact ⟨_, hs, mtSteps_trans hrest (mtStepsPlus_to_steps h2)⟩

/-- Composing `MtStepsPlus` followed by `MtSteps` yields `MtStepsPlus`. -/
theorem mtStepsPlus_of_plus_steps {prog : Arm64.Program} {ms1 ms2 ms3 : MtState}
    (h1 : MtStepsPlus prog ms1 ms2) (h2 : MtSteps prog ms2 ms3) :
    MtStepsPlus prog ms1 ms3 := by
  rcases h1 with ⟨ms', hstep, hrest⟩
  exact ⟨ms', hstep, mtSteps_trans hrest h2⟩

/-- Observer trace projection distributes over list concatenation. -/
theorem projectTrace_append {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (t1 t2 : List TraceEvent) :
    obs.projectTrace (t1 ++ t2) = obs.projectTrace t1 ++ obs.projectTrace t2 := by
  simp [ProcessObserver.projectTrace, List.filterMap_append]

/-- Prefix monotonicity of raw OS `TraceEvent` logs along every single `MtStepU prog` step. -/
def OsTracePrefixMono (prog : Arm64.Program) : Prop :=
  ∀ ms ms', MtStepU prog ms ms' →
    ∃ δ, ms'.toLinuxOsState.trace = ms.toLinuxOsState.trace ++ δ

/-- Every `MtStep prog ms tid ms'` extends `ms.toLinuxOsState.trace` monotonically whenever pure
    instructions and `prog.svc` extend `s.os.trace` monotonically: all multi-threaded syscalls
    (`clone`, `exit`, `exit_group`, `gettid`, `set_tid_address`, `futex`, `tgkill`), `halt_unmapped`,
    `futex_spurious_wake`, and `futex_deadlock_stutter` preserve `ms.shared.trace` identically. -/
theorem mtStep_os_trace_prefix {prog : Arm64.Program}
    (hpure : ∀ (inst : Instr) (s : State), (execInstPure inst s).os.trace = s.os.trace)
    (hsvc_mono : ∀ s s', evalSvcRel prog.svc s s' → ∃ δ, s'.os.trace = s.os.trace ++ δ)
    {ms ms' : MtState} {tid : Tid} (hstep : MtStep prog ms tid ms') :
    ∃ δ, ms'.toLinuxOsState.trace = ms.toLinuxOsState.trace ++ δ := by
  have htr_eq : ∀ (m : MtState), m.toLinuxOsState.trace = m.shared.trace := fun _ => rfl
  rw [htr_eq ms', htr_eq ms]
  have hnil : ∀ (t : List TraceEvent), t = t ++ [] := fun t => (List.append_nil t).symm
  cases hstep with
  | exec _h1 _h2 _h3 _h4 _h5 _h6 h_exec =>
    rename_i ts inst s'
    refine ⟨[], ?_⟩
    have hcore_tr : ∀ (s0 s1 : State), (execInstCore inst s0).Rel s1 → s1.os.trace = s0.os.trace := by
      intro s0 s1 hrel
      unfold execInstCore at hrel
      split at hrel
      · dsimp only [] at hrel
        split at hrel
        · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; rfl
        · split at hrel
          · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; rfl
          · dsimp only [ExecResult.Rel] at hrel; rcases hrel with ⟨_, rfl⟩; rfl
      · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hpure _ _
    have htr : s'.os.trace = (ms.toThreadSingle ts).os.trace := by
      unfold execInst at h_exec
      cases hmp : (ms.toThreadSingle ts).sve.pendingMovprfx with
      | none => rw [hmp] at h_exec; dsimp only [] at h_exec; exact hcore_tr _ _ h_exec
      | some mp =>
        rw [hmp] at h_exec; dsimp only [] at h_exec
        split at h_exec
        · exact hcore_tr
            { ms.toThreadSingle ts with sve := { (ms.toThreadSingle ts).sve with pendingMovprfx := none } }
            s' h_exec
        · dsimp only [ExecResult.Rel] at h_exec; rw [h_exec]; rfl
    change s'.os.trace = ms.shared.trace ++ []
    rw [htr]; exact hnil _
  | exec_svc _h1 _h2 _h3 _h4 _h5 _h6 hsvc =>
    rename_i ts
    unfold MtSvcStep at hsvc; dsimp only at hsvc
    cases hthr : prog.threading with
    | singleThread =>
      simp only [hthr] at hsvc
      rcases hsvc with ⟨s', hs', hms'⟩
      subst hms'
      exact hsvc_mono _ _ hs'
    | multiThread =>
      simp only [hthr] at hsvc
      have ite_el {c : Prop} [Decidable c] {P1 P2 Q : Prop}
          (hi : if c then P1 else P2) (h1 : P1 → Q) (h2 : P2 → Q) : Q := by
        by_cases hc : c
        · simp only [hc, ↓reduceIte] at hi; exact h1 hi
        · simp only [hc, ↓reduceIte] at hi; exact h2 hi
      have hret_tr : ∀ ret, mtRetVal ms tid ts ret ms' → ms'.shared.trace = ms.shared.trace := by
        intro ret h; rcases h with ⟨_, _, _, rfl⟩; rfl
      generalize hnr_eq : (ms.toThreadSingle ts).readReg64 Reg.x8 = nr at hsvc
      by_cases h1 : (nr == SYS_CLONE) = true
      · simp only [h1, ↓reduceIte] at hsvc
        unfold MtCloneStep at hsvc; dsimp only at hsvc
        split at hsvc
        · subst hsvc; exact ⟨[], hnil _⟩
        · rcases hsvc with ⟨_, _, _, ⟨_, _, hms'⟩ | ⟨_, _, _, _, _, hsvc⟩⟩
          · subst hms'; exact ⟨[], hnil _⟩
          · split at hsvc
            · subst hsvc; exact ⟨[], hnil _⟩
            · rcases hsvc with ⟨_, _, _, _, hms'⟩; subst hms'; exact ⟨[], hnil _⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h2 : (nr == SYS_EXIT) = true
      · simp only [h2, ↓reduceIte] at hsvc
        have htr_eq : ms'.shared.trace = ms.shared.trace := by
          unfold MtExitThreadStep at hsvc
          rcases hsvc with ⟨_, _, _, _, _, hsvc⟩
          exact ite_el hsvc (fun h => by subst h; rfl)
            (fun h => by
              dsimp (config := { zetaHave := true }) only [] at h
              split at h
              · subst h; rfl
              · subst h; rfl
              · subst h; rfl
              · rcases h with ⟨_, _, _, _, _, h⟩; subst h; rfl)
        exact ⟨[], by rw [htr_eq]; exact hnil _⟩
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h3 : (nr == SYS_EXIT_GROUP) = true
      · simp only [h3, ↓reduceIte] at hsvc
        unfold MtExitGroupStep at hsvc; dsimp only at hsvc
        rcases hsvc with ⟨_, _, _, hms'⟩; subst hms'; exact ⟨[], hnil _⟩
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h4 : (nr == SYS_GETTID) = true
      · simp only [h4, ↓reduceIte] at hsvc
        rcases hsvc with ⟨_, _, _, hms'⟩; subst hms'; exact ⟨[], hnil _⟩
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h5 : (nr == SYS_SET_TID_ADDRESS) = true
      · simp only [h5, ↓reduceIte] at hsvc
        rcases hsvc with ⟨_, _, _, hms'⟩; subst hms'; exact ⟨[], hnil _⟩
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h6 : (nr == SYS_FUTEX) = true
      · simp only [h6, ↓reduceIte] at hsvc
        have htr_eq : ms'.shared.trace = ms.shared.trace := by
          unfold MtFutexStep at hsvc
          refine ite_el hsvc ?_
            (fun h => ite_el h ?_
              (fun h => ite_el h ?_
                (fun h => ite_el h ?_
                  (fun h => by subst h; rfl))))
          · intro h
            refine ite_el h (fun h => by subst h; rfl) fun ⟨_, _, _, h⟩ => ?_
            refine ite_el h (fun h => by subst h; rfl) fun h => ?_
            cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
                (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
            | errno _ => rw [hfk] at h; subst h; rfl
            | trap _ => rw [hfk] at h; subst h; rfl
            | ok u =>
              cases u; rw [hfk] at h; dsimp only at h
              exact ite_el h (fun h => by subst h; rfl)
                (fun h => ite_el h (fun h => by subst h; rfl)
                  (fun h => ite_el h (fun h => by subst h; rfl) (fun h => by subst h; rfl)))
          · rintro ⟨_, _, _, h⟩
            refine ite_el h (fun h => by subst h; rfl) fun h => ?_
            cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
                (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
            | errno _ => rw [hfk] at h; subst h; rfl
            | trap _ => rw [hfk] at h; subst h; rfl
            | ok u => cases u; rw [hfk] at h; rcases h with ⟨_, _, _, _, _, rfl⟩; rfl
          · rintro ⟨_, _, _, h⟩
            refine ite_el h (fun h => by subst h; rfl) fun h => ?_
            cases hfk1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
                (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
            | errno _ => rw [hfk1] at h; subst h; rfl
            | trap _ => rw [hfk1] at h; subst h; rfl
            | ok u1 =>
              cases u1; rw [hfk1] at h; dsimp only at h
              cases hfk2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x4)
                  (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
              | errno _ => rw [hfk2] at h; subst h; rfl
              | trap _ => rw [hfk2] at h; subst h; rfl
              | ok u2 =>
                cases u2; rw [hfk2] at h; dsimp only at h
                exact ite_el h (fun h => by subst h; rfl)
                  (fun h => ite_el h (fun h => by subst h; rfl)
                    (fun h => ite_el h (fun h => by subst h; rfl)
                      (fun h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩; rfl)))
          · rintro ⟨_, _, _, h⟩
            cases hfk1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
                (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
            | errno _ => rw [hfk1] at h; subst h; rfl
            | trap _ => rw [hfk1] at h; subst h; rfl
            | ok u1 =>
              cases u1; rw [hfk1] at h; dsimp only at h
              cases hfk2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x4)
                  (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) true with
              | errno _ => rw [hfk2] at h; subst h; rfl
              | trap _ => rw [hfk2] at h; subst h; rfl
              | ok u2 =>
                cases u2; rw [hfk2] at h; dsimp only at h
                rcases hdec : futexWakeOpDecode (((ms.toThreadSingle ts).readReg64 Reg.x5).truncate 32) with
                  ⟨opCode, cmpCode, oparg, cmparg⟩
                rw [hdec] at h; dsimp only at h
                cases hcomp : futexWakeOpCompute opCode 0#32 oparg with
                | none => rw [hcomp] at h; subst h; rfl
                | some _ =>
                  rw [hcomp] at h; dsimp only at h
                  refine ite_el h (fun h => by subst h; rfl)
                    (fun h => ite_el h (fun h => by subst h; rfl) fun h => ?_)
                  cases hcmp : futexWakeOpCmp cmpCode
                      (ms.shared.mem.read32 ((ms.toThreadSingle ts).readReg64 Reg.x4)) cmparg with
                  | none => rw [hcmp] at h; subst h; rfl
                  | some _ =>
                    rw [hcmp] at h; rcases h with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; rfl
        exact ⟨[], by rw [htr_eq]; exact hnil _⟩
      simp only [h6, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h7 : (nr == SYS_TGKILL) = true
      · simp only [h7, ↓reduceIte] at hsvc
        unfold MtTgkillStep at hsvc
        refine ite_el hsvc (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
          ite_el h (fun h => ?_) (fun h => ?_)
        · cases hm : ms.threads ((ts.regs.read 1#5).truncate 32).toNat <;> rw [hm] at h <;> dsimp only at h
          · refine ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩)
              (fun h => by subst h; exact ⟨[], hnil _⟩)
          · refine ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
              ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩)
                (fun h => by subst h; exact ⟨[], hnil _⟩)
        · cases hm : ms.threads ((ts.regs.read 1#5).truncate 32).toNat <;> rw [hm] at h <;> dsimp only at h
          · exact ⟨[], by rw [hret_tr _ h]; exact hnil _⟩
          · refine ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
              ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
              ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
              ite_el h (fun h => ?_) (fun h => ?_)
            · rcases h with ⟨_, s', hs', rfl⟩ | ⟨_, h⟩
              · exact hsvc_mono _ _ hs'
              · refine ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h => ?_
                rcases h with ⟨_, _, _, rfl⟩; exact ⟨[], hnil _⟩
            · refine ite_el h (fun h => ?_) (fun h => by subst h; exact ⟨[], hnil _⟩)
              refine ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h => ?_
              rcases h with ⟨_, _, _, hms'⟩
              by_cases hst : (((ts.regs.read 1#5).truncate 32).toNat == tid) = true
              · simp only [hst, ↓reduceIte] at hms'; subst hms'; exact ⟨[], hnil _⟩
              · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hms'; subst hms'; exact ⟨[], hnil _⟩
      simp only [h7, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h8 : (nr == SYS_RT_SIGPROCMASK) = true
      · simp only [h8, ↓reduceIte] at hsvc
        unfold MtRtSigprocmaskStep at hsvc
        refine ite_el hsvc (fun h => by rcases h with ⟨s', hs', rfl⟩; exact hsvc_mono _ _ hs') fun h =>
          ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
          ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
          ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
          ite_el h (fun h => by subst h; exact ⟨[], hnil _⟩) fun h =>
          ite_el h (fun h => ⟨[], by rw [hret_tr _ h]; exact hnil _⟩) fun h =>
          ite_el h (fun h => by subst h; exact ⟨[], hnil _⟩) fun h =>
          ite_el h (fun h => by subst h; exact ⟨[], hnil _⟩) fun h => ?_
        rcases h with ⟨_, _, _, rfl⟩; exact ⟨[], hnil _⟩
      simp only [h8, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h9 : (nr == SYS_RT_SIGRETURN) = true
      · simp only [h9, ↓reduceIte] at hsvc
        unfold MtSigReturnStep at hsvc; dsimp only at hsvc
        split at hsvc
        · unfold forceSigsegvState at hsvc; dsimp only at hsvc; split at hsvc <;> (subst hsvc; exact ⟨[], hnil _⟩)
        · split at hsvc
          · subst hsvc; exact ⟨[], hnil _⟩
          · split at hsvc
            · unfold forceSigsegvState at hsvc; dsimp only at hsvc; split at hsvc <;> (subst hsvc; exact ⟨[], hnil _⟩)
            · split at hsvc
              · unfold forceSigsegvState at hsvc; dsimp only at hsvc; split at hsvc <;> (subst hsvc; exact ⟨[], hnil _⟩)
              · subst hsvc; exact ⟨[], hnil _⟩
              · rcases hsvc with ⟨_, _, _, rfl⟩; exact ⟨[], hnil _⟩
      simp only [h9, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h10 : ((nr == SYS_RT_SIGACTION) && isMtRtSigactionFlush (ms.toThreadSingle ts)) = true
      · simp only [h10, ↓reduceIte] at hsvc
        unfold MtRtSigactionFlushStep at hsvc; dsimp only at hsvc
        rcases hsvc with ⟨s', hs', rfl⟩
        exact hsvc_mono _ _ hs'
      simp only [h10, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h11 : ((nr == SYS_CLOCK_GETTIME) && ms.shared.monoNs.isSome &&
          isMonotonicClockId ((ts.regs.read 0#5).truncate 32)) = true
      · simp only [h11, ↓reduceIte] at hsvc
        unfold MtClockGettimeStep at hsvc; dsimp only at hsvc
        split at hsvc
        · exact ⟨[], by rw [hret_tr _ hsvc]; exact hnil _⟩
        · rcases hsvc with ⟨_, _, _, rfl⟩; exact ⟨[], hnil _⟩
      simp only [h11, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases h12 : (nr == SYS_TKILL) = true
      · simp only [h12, ↓reduceIte] at hsvc
        rcases hsvc with ⟨_, _, _, hs', hms'⟩ | ⟨_, hms'⟩
        · subst hms'; exact hsvc_mono _ _ hs'
        · subst hms'; exact ⟨[], hnil _⟩
      simp only [h12, Bool.false_eq_true, ↓reduceIte] at hsvc
      rcases hsvc with ⟨s', hs', hms'⟩
      subst hms'
      exact hsvc_mono _ _ hs'
  | exec_svc_movprfx _ _ _ _ _ _ => exact ⟨[], hnil _⟩
  | deliver_sig _ _ _ _ _ _ _ hdel =>
    unfold MtDeliverSigStep at hdel
    extract_lets bit fromPriv privPending' sharedPending' sa at hdel
    cases h1 : (‹BitVec 32› == LINUX_SIGKILL)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdel
      cases h2 : (‹BitVec 32› == LINUX_SIGSTOP)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hdel
        cases h3 : (sa.handler == SIG_IGN)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hdel
          cases h4 : (sa.handler == SIG_DFL)
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hdel
            split at hdel
            · subst hdel; exact ⟨[], hnil _⟩
            · split at hdel
              · unfold forceSigsegvState at hdel; dsimp only at hdel; split at hdel <;> (subst hdel; exact ⟨[], hnil _⟩)
              · rcases hdel with ⟨_, _, _, _, _, hms'⟩
                have htr_eq : ms'.shared.trace = ms.shared.trace := by rw [hms']; rfl
                exact ⟨[], by rw [htr_eq]; exact hnil _⟩
          · simp only [h4, ↓reduceIte] at hdel
            cases hd : defaultSigDisposition ‹BitVec 32› <;> rw [hd] at hdel <;> dsimp only at hdel <;>
              (subst hdel; exact ⟨[], hnil _⟩)
        · simp only [h3, ↓reduceIte] at hdel; subst hdel; exact ⟨[], hnil _⟩
      · simp only [h2, ↓reduceIte] at hdel; subst hdel; exact ⟨[], hnil _⟩
    · simp only [h1, ↓reduceIte] at hdel; subst hdel; exact ⟨[], hnil _⟩
  | exec_rt_sigreturn_trampoline _ _ _ _ _ _ _ hsr =>
    unfold MtSigReturnStep at hsr; dsimp only at hsr
    split at hsr
    · unfold forceSigsegvState at hsr; dsimp only at hsr; split at hsr <;> (subst hsr; exact ⟨[], hnil _⟩)
    · split at hsr
      · subst hsr; exact ⟨[], hnil _⟩
      · split at hsr
        · unfold forceSigsegvState at hsr; dsimp only at hsr; split at hsr <;> (subst hsr; exact ⟨[], hnil _⟩)
        · split at hsr
          · unfold forceSigsegvState at hsr; dsimp only at hsr; split at hsr <;> (subst hsr; exact ⟨[], hnil _⟩)
          · subst hsr; exact ⟨[], hnil _⟩
          · rcases hsr with ⟨_, _, _, rfl⟩; exact ⟨[], hnil _⟩
  | futex_signal_wake _ _ _ _ _ _ hwk =>
    rcases hwk with ⟨_, _, _, rfl | ⟨_, _, _, _, _, rfl⟩⟩ <;> exact ⟨[], hnil _⟩
  | futex_spurious_wake _ _ _ _ _ _ => exact ⟨[], hnil _⟩
  | futex_deadlock_stutter _ _ _ _ _ _ => exact ⟨[], hnil _⟩
  | halt_unmapped _ _ _ _ _ _ => exact ⟨[], hnil _⟩

/-- Reduce `OsTracePrefixMono prog` to pure-instruction and `prog.svc` trace monotonicity. -/
theorem osTracePrefixMono_of_pure_and_svc {prog : Arm64.Program}
    (hpure : ∀ (inst : Instr) (s : State), (execInstPure inst s).os.trace = s.os.trace)
    (hsvc_mono : ∀ s s', evalSvcRel prog.svc s s' → ∃ δ, s'.os.trace = s.os.trace ++ δ) :
    OsTracePrefixMono prog :=
  fun _ _ ⟨_, hstep⟩ => mtStep_os_trace_prefix hpure hsvc_mono hstep

/-! ### `OsTracePrefixMono Program.pureMem` -/

private theorem os_ite {p : Prop} [Decidable p] {a b : State} {o : LinuxOsState}
    (ha : a.os = o) (hb : b.os = o) : (if p then a else b).os = o := by
  split <;> assumption

private theorem os_ite_bool {b : Bool} {t f : State} {o : LinuxOsState}
    (ht : t.os = o) (hf : f.os = o) : (if b = true then t else f).os = o := by
  cases b <;> assumption

private theorem os_option {α : Type} {x : Option α} {n : State} {f : α → State} {o : LinuxOsState}
    (hn : n.os = o) (hf : ∀ a, (f a).os = o) :
    (match x with | none => n | some a => f a).os = o := by
  cases x with
  | none => exact hn
  | some a => exact hf a

private theorem os_except {ε α : Type} {e : Except ε α} {fe : ε → State} {fo : α → State}
    {o : LinuxOsState} (he : ∀ x, (fe x).os = o) (ho : ∀ x, (fo x).os = o) :
    (match e with | .error x => fe x | .ok x => fo x).os = o := by
  cases e with
  | error x => exact he x
  | ok x => exact ho x

private theorem os_applyWb {s : State} {wb : Option (Reg × BitVec 64)} {o : LinuxOsState}
    (hs : s.os = o) : (match wb with | some (r, v) => s.writeReg64 r v | none => s).os = o := by
  cases wb <;> exact hs

private theorem applySimdResult_os (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).os = s.os := by
  cases r <;> rfl

private theorem applySimdSatResult_os (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (satFlags : Option (BitVec 32)) :
    (applySimdSatResult s rd r satFlags).os = s.os := by
  cases r <;> cases satFlags <;> rfl

private theorem execLdN_goRegs_os (zt : BitVec 5) (loadOneReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (cur s' : State),
      Sve.execLdN.goRegs zt loadOneReg rem r cur = some s' → s'.os = cur.os
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOneReg r with
    | none => rw [hl] at h; cases h
    | some zVal =>
      rw [hl] at h
      exact execLdN_goRegs_os zt loadOneReg k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal) s' h

private theorem execLdN_os (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    (Sve.execLdN nreg es pg zt addr s).os = s.os := by
  dsimp only [Sve.execLdN]
  cases h : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => rfl
  | some s' => exact execLdN_goRegs_os zt _ nreg 0 s s' h

private theorem execSveMemOrCtrl?_os (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat' (first
      | (cases h
         try dsimp only [Sve.execLd1Normal, Sve.execLd1, Sve.execSt1, Sve.execLd1rq, Sve.execStN]
         repeat' (first | rfl | exact execLdN_os _ _ _ _ _ _ | split)
         done)
      | (split at h)))

private theorem execSveArith?_os (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat' (first
      | (cases h; first | rfl | (split <;> rfl) | done)
      | (split at h)))

private theorem execSveFp?_os (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : s'.os = s.os := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat' (first
      | (cases h; first | rfl | (split <;> rfl) | done)
      | (split at h)))

private theorem execSveInst_os (op : SveInstr) (s : State) :
    (execSveInst op s).os = s.os := by
  unfold execSveInst
  split
  · rfl
  · split
    · rfl
    · cases h1 : Sve.execMemOrCtrl? op s with
      | some s' => exact execSveMemOrCtrl?_os op s s' h1
      | none =>
        cases h2 : Sve.execArith? op s with
        | some s' => exact execSveArith?_os op s s' h2
        | none =>
          cases h3 : Sve.execFp? op s with
          | some s' => exact execSveFp?_os op s s' h3
          | none => rfl

private theorem simdLoadRegsUntag_os (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize)
    (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m n vt ea s).os = s.os
  | 0, _, _, _ => rfl
  | n + 1, vt, ea, _ =>
    simdLoadRegsUntag_os untag sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _

private theorem execInstPure_os (inst : Instr) (s : State) :
    (execInstPure inst s).os = s.os := by
  cases inst
  case simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    refine os_ite rfl (os_ite rfl (os_ite ?_ ?_))
    · refine os_ite rfl ?_
      cases postIdx <;> exact simdLoadRegsUntag_os _ _ s.mem nregs vt _ s
    · refine os_ite rfl ?_
      cases postIdx <;> rfl
  case simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    refine os_ite rfl (os_ite rfl (os_ite ?_ ?_))
    · refine os_ite rfl ?_
      cases postIdx <;> (repeat' (first | rfl | split))
    · refine os_ite rfl ?_
      cases postIdx <;> rfl
  case simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    refine os_ite rfl (os_ite rfl (os_ite ?_ ?_))
    · refine os_ite rfl ?_
      cases postIdx <;> (repeat' (first | rfl | split))
    · refine os_ite rfl ?_
      cases postIdx <;> rfl
  all_goals
    dsimp only [execInstPure, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry,
      execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    repeat (first
      | rfl
      | exact os_applyWb rfl
      | exact applySimdResult_os _ _ _
      | exact applySimdSatResult_os _ _ _ _
      | exact execSveInst_os _ _
      | (with_reducible apply os_ite)
      | (with_reducible apply os_ite_bool)
      | (with_reducible apply os_option)
      | (with_reducible apply os_except)
      | (intro _; try rfl)
      | split)

private def TracePrefix (t1 t2 : List TraceEvent) : Prop :=
  ∃ δ, t2 = t1 ++ δ

private theorem TracePrefix.refl {t : List TraceEvent} : TracePrefix t t :=
  ⟨[], (List.append_nil t).symm⟩

private theorem TracePrefix.trans {t1 t2 t3 : List TraceEvent}
    (h1 : TracePrefix t1 t2) (h2 : TracePrefix t2 t3) : TracePrefix t1 t3 := by
  rcases h1 with ⟨δ1, rfl⟩; rcases h2 with ⟨δ2, rfl⟩
  exact ⟨δ1 ++ δ2, List.append_assoc _ _ _⟩

private theorem TracePrefix.append_right {t : List TraceEvent} (evs : List TraceEvent) :
    TracePrefix t (t ++ evs) := ⟨evs, rfl⟩

private theorem TracePrefix.of_eq {t1 t2 : List TraceEvent} (h : t2 = t1) :
    TracePrefix t1 t2 := h ▸ .refl

private theorem TracePrefix.of_eq_append {t1 t2 : List TraceEvent} (evs : List TraceEvent)
    (h : t2 = t1) : TracePrefix t1 (t2 ++ evs) := h ▸ ⟨evs, rfl⟩

private theorem srTracePrefix_ite {c : Prop} [inst : Decidable c] {t : List TraceEvent}
    {a b : AsmCore.SyscallResult}
    (ha : TracePrefix t a.os.trace) (hb : TracePrefix t b.os.trace) :
    TracePrefix t (if c then a else b).os.trace := by
  cases inst <;> assumption

private theorem osTracePrefix_ite {c : Prop} [inst : Decidable c] {t : List TraceEvent}
    {a b : LinuxOsState}
    (ha : TracePrefix t a.trace) (hb : TracePrefix t b.trace) :
    TracePrefix t (if c then a else b).trace := by
  cases inst <;> assumption

private theorem srTracePrefix_retVal {mem : Memory} {os : LinuxOsState} {ret : BitVec 64} :
    TracePrefix os.trace (AsmCore.SyscallResult.retVal mem os ret).os.trace := .refl

private theorem srTracePrefix_retVal_setFs {mem : Memory} {os : LinuxOsState}
    {fs' : FsState} {ret : BitVec 64} :
    TracePrefix os.trace (AsmCore.SyscallResult.retVal mem (os.setFs fs') ret).os.trace := .refl

private theorem srTracePrefix_retVal_appendTrace {mem : Memory} {os : LinuxOsState}
    {evs : List TraceEvent} {ret : BitVec 64} :
    TracePrefix os.trace (AsmCore.SyscallResult.retVal mem (os.appendTrace evs) ret).os.trace :=
  .append_right evs

private theorem srTracePrefix_retVal_setFs_appendTrace {mem : Memory} {os : LinuxOsState}
    {fs' : FsState} {evs : List TraceEvent} {ret : BitVec 64} :
    TracePrefix os.trace
      (AsmCore.SyscallResult.retVal mem ((os.setFs fs').appendTrace evs) ret).os.trace :=
  .append_right evs

private theorem srTracePrefix_trap {mem : Memory} {os : LinuxOsState} {msg : String} :
    TracePrefix os.trace (AsmCore.SyscallResult.trap mem os msg).os.trace := .refl

private theorem fsizeExceededResult_tracePrefix (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.fsizeExceededResult mem os).os.trace := by
  unfold AsmCore.fsizeExceededResult; dsimp only
  exact srTracePrefix_ite .refl (srTracePrefix_ite .refl .refl)

private theorem tracePrefix_of_ite_except_error {c : Prop} [Decidable c]
    {mem : Memory} {os : LinuxOsState} {okVal : Nat} {res : AsmCore.SyscallResult}
    (h : (if c then Except.error (AsmCore.fsizeExceededResult mem os) else Except.ok okVal) = .error res) :
    TracePrefix os.trace res.os.trace := by
  split at h <;> cases h
  exact fsizeExceededResult_tracePrefix mem os

private theorem tracePrefix_of_ite_opt_none {c : Prop} [Decidable c]
    {os : LinuxOsState} {res : AsmCore.SyscallResult}
    (h : (if c then (none : Option AsmCore.SyscallResult) else none) = some res) :
    TracePrefix os.trace res.os.trace := by
  split at h <;> cases h

private theorem tracePrefix_of_ite_opt_fsize {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    {mem : Memory} {os : LinuxOsState} {res : AsmCore.SyscallResult}
    (h : (if c1 then (if c2 then some (AsmCore.fsizeExceededResult mem os) else none) else none) = some res) :
    TracePrefix os.trace res.os.trace := by
  split at h
  · split at h <;> cases h
    exact fsizeExceededResult_tracePrefix mem os
  · cases h

private theorem readIovecs_error_tracePrefix (mem : Memory) (os : LinuxOsState) :
    ∀ (vec : BitVec 64) (n : Nat) (e : AsmCore.SyscallResult),
      AsmCore.readIovecs mem os vec n = .error e → TracePrefix os.trace e.os.trace
  | _, 0, _, h => by cases h
  | vec, n + 1, e, h => by
    unfold AsmCore.readIovecs at h
    split at h
    · cases h; exact .refl
    · split at h
      · cases h; exact .refl
      · dsimp only at h
        split at h
        · cases h; exact .refl
        · cases hr : AsmCore.readIovecs mem os (vec + 16#64) n with
          | error e' =>
            rw [hr] at h
            simp only [Except.map] at h
            cases h
            exact readIovecs_error_tracePrefix mem os (vec + 16#64) n e hr
          | ok segs =>
            rw [hr] at h; simp only [Except.map] at h; cases h

private theorem execIovLoop_tracePrefix {step : AsmCore.SyscallHandler}
    (hstep : ∀ abi args mem os, TracePrefix os.trace (step abi args mem os).os.trace)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat),
      TracePrefix os.trace (AsmCore.execIovLoop step abi args mem os acc segs).os.trace
  | [], _, _, _ => .refl
  | (base, len) :: rest, mem, os, acc => by
    unfold AsmCore.execIovLoop; dsimp only
    have hr := hstep abi { args with a1 := base, a2 := len } mem os
    generalize step abi { args with a1 := base, a2 := len } mem os = r at hr ⊢
    cases r.status
    · dsimp only
      refine srTracePrefix_ite (srTracePrefix_ite hr hr) (srTracePrefix_ite hr ?_)
      exact hr.trans (execIovLoop_tracePrefix hstep abi args rest r.mem r.os (acc + r.ret.toNat))
    all_goals exact hr

private theorem execEventfdRead_tracePrefix
    (abi : AsmCore.SyscallAbi) (bufPtr count fd : BitVec 64) (desc : FdEntry)
    (efd : EventfdDesc) (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execEventfdRead abi bufPtr count fd desc efd mem os).os.trace := by
  unfold AsmCore.execEventfdRead; dsimp only
  repeat' (first | exact .refl | (with_reducible apply srTracePrefix_ite))

private theorem execEventfdWrite_tracePrefix
    (abi : AsmCore.SyscallAbi) (bufPtr count fd : BitVec 64) (desc : FdEntry)
    (efd : EventfdDesc) (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execEventfdWrite abi bufPtr count fd desc efd mem os).os.trace := by
  unfold AsmCore.execEventfdWrite; dsimp only
  repeat' (first | exact .refl | (with_reducible apply srTracePrefix_ite))

private theorem execRead_tracePrefix
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execRead abi args mem os).os.trace := by
  unfold AsmCore.execRead; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => exact .refl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    repeat' (first
      | exact .refl
      | exact .append_right _
      | exact execEventfdRead_tracePrefix ..
      | (with_reducible apply srTracePrefix_ite)
      | split)

private theorem execWriteCommon_tracePrefix (useExplicitPos : Bool)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execWriteCommon abi args mem os useExplicitPos).os.trace := by
  unfold AsmCore.execWriteCommon; dsimp only
  (with_reducible apply srTracePrefix_ite); · exact .refl
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ | trap _ => exact .refl
  | ok p =>
    rcases p with ⟨fd32, slot, ofd⟩; dsimp only
    (with_reducible apply srTracePrefix_ite); · exact .refl
    with_reducible apply srTracePrefix_ite
    · repeat' (first | exact .refl | exact .append_right _ | (with_reducible apply srTracePrefix_ite) | split)
    · (with_reducible apply srTracePrefix_ite); · exact srTracePrefix_ite .refl (srTracePrefix_ite .refl .refl)
      (with_reducible apply srTracePrefix_ite); · exact .refl
      (with_reducible apply srTracePrefix_ite); · exact srTracePrefix_ite .refl .refl
      (with_reducible apply srTracePrefix_ite)
      · split
        · exact srTracePrefix_ite .refl (execEventfdWrite_tracePrefix ..)
        · exact srTracePrefix_ite .refl .refl
        · exact .refl
      (with_reducible apply srTracePrefix_ite); · exact .refl
      (with_reducible apply srTracePrefix_ite); · exact .refl
      (with_reducible apply srTracePrefix_ite); · exact .refl
      (with_reducible apply srTracePrefix_ite); · exact .refl
      cases os.rlimits.rlimFsize with
      | none =>
        dsimp only
        repeat' (first | exact .refl | exact .append_right _ | (with_reducible apply srTracePrefix_ite))
      | some lim =>
        dsimp only
        split
        · rename_i heq
          exact tracePrefix_of_ite_except_error heq
        · repeat' (first
            | (with_reducible apply srTracePrefix_retVal)
            | (with_reducible apply srTracePrefix_retVal_setFs)
            | (with_reducible apply srTracePrefix_retVal_setFs_appendTrace)
            | (with_reducible apply srTracePrefix_trap)
            | (with_reducible apply srTracePrefix_ite))

private theorem execWrite_tracePrefix
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execWrite abi args mem os).os.trace :=
  execWriteCommon_tracePrefix false abi args mem os

private theorem execRwvCommon_tracePrefix {step : AsmCore.SyscallHandler}
    (hstep : ∀ abi args mem os, TracePrefix os.trace (step abi args mem os).os.trace)
    (isRead : Bool) (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execRwvCommon step isRead abi args mem os).os.trace := by
  unfold AsmCore.execRwvCommon; dsimp only
  with_reducible apply srTracePrefix_ite
  · repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)
    cases hr : AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
    | error e => exact readIovecs_error_tracePrefix mem os _ _ e hr
    | ok segs =>
      dsimp only
      repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)
  · generalize step abi { args with a1 := 0#64, a2 := 0#64 } mem os = probe
    cases probe.status
    · dsimp only
      repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)
      cases hr : AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
      | error e => exact readIovecs_error_tracePrefix mem os _ _ e hr
      | ok segs =>
        dsimp only
        repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ | trap _ => exact .refl
        | ok p =>
          rcases p with ⟨_, desc⟩; dsimp only
          (with_reducible apply srTracePrefix_ite); · exact .refl
          with_reducible apply srTracePrefix_ite
          · cases os.rlimits.rlimFsize with
            | none => exact execIovLoop_tracePrefix hstep abi args segs mem os 0
            | some lim =>
              dsimp only
              exact srTracePrefix_ite (fsizeExceededResult_tracePrefix mem os)
                (execIovLoop_tracePrefix hstep abi args _ mem os 0)
          · exact execIovLoop_tracePrefix hstep abi args segs mem os 0
    all_goals exact .refl

private theorem applyOpenVerdict_tracePrefix (mem : Memory) (os : LinuxOsState)
    (v : AsmCore.OpenVerdict) :
    TracePrefix os.trace (AsmCore.applyOpenVerdict mem os v).os.trace := by
  cases v with
  | opened _ _ o => cases o <;> first | exact .refl | exact .append_right _
  | errno _ => exact .refl
  | trap _ => exact .refl

private theorem execOpenat_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execOpenat s).os.trace := by
  unfold Arm64.execOpenat AsmCore.execOpenat; dsimp only
  cases AsmCore.checkOpenFlags arm64Abi ((s.readReg64 Reg.x2).truncate 32) with
  | some v => exact applyOpenVerdict_tracePrefix s.mem s.os v
  | none =>
    cases readCString s.mem (s.readReg64 Reg.x1) with
    | trap _ => exact .refl
    | errno _ => cases s.os.fs.allocFdFrom 0 <;> exact .refl
    | ok rawPath =>
      exact applyOpenVerdict_tracePrefix s.mem s.os _

private theorem execOpenat2_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execOpenat2 s).os.trace := by
  change TracePrefix s.os.trace (AsmCore.execOpenat2 arm64Abi (arm64Args s) s.mem s.os).os.trace
  unfold AsmCore.execOpenat2; dsimp only
  repeat' (first
    | (with_reducible apply srTracePrefix_retVal)
    | (with_reducible apply srTracePrefix_trap)
    | (with_reducible apply applyOpenVerdict_tracePrefix)
    | (with_reducible apply srTracePrefix_ite)
    | split)

private theorem execMunmap_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execMunmap s).os.trace := by
  unfold Arm64.execMunmap AsmCore.execMunmap; dsimp only
  repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)

private theorem execMmapAt_tracePrefix (mem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat) :
    TracePrefix os.trace
      (AsmCore.execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData).os.trace := by
  unfold AsmCore.execMmapAt; dsimp only
  cases reclaimed == 0 <;> repeat' (first | with_reducible apply srTracePrefix_ite | exact .refl)

private theorem execRtSigaction_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execRtSigaction s).os.trace := by
  unfold Arm64.execRtSigaction AsmCore.execRtSigaction; dsimp only
  cases s.readReg64 Reg.x1 == 0#64
  · cases ((s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT &&
      s.mem.read64 (s.readReg64 Reg.x1) == SIG_IGN) <;>
      repeat' (first | with_reducible apply srTracePrefix_ite | exact .refl)
  · repeat' (first | with_reducible apply srTracePrefix_ite | exact .refl)

private theorem execRtSigprocmask_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execRtSigprocmask s).os.trace := by
  unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask; dsimp only
  cases s.readReg64 Reg.x1 == 0#64 <;>
    repeat' (first | with_reducible apply srTracePrefix_ite | exact .refl)

private theorem elim_rel_exists_tp {α : Type} {P : α → Prop} {R : Prop}
    (h : ∃ x, P x) (k : ∀ x, P x → R) : R := by
  obtain ⟨x, hx⟩ := h; exact k x hx

private theorem elim_rel_and_tp {P Q R : Prop} (h : P ∧ Q) (k : Q → R) : R := k h.2

private theorem elim_rel_or_tp {P Q R : Prop} (h : P ∨ Q) (kp : P → R) (kq : Q → R) : R :=
  h.elim kp kq

private theorem elim_rel_ite_tp {c : Prop} [Decidable c] {a b R : Prop}
    (h : if c then a else b) (ha : a → R) (hb : b → R) : R := by
  split at h
  · exact ha h
  · exact hb h

private theorem execMmapRel_tracePrefix (s s' : State) (h : Arm64.execMmapRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execMmapRel AsmCore.execMmapRel at h
  dsimp only at h
  repeat' (first
    | (subst h; first
        | exact .refl
        | exact execMmapAt_tracePrefix _ _ _ _ _ _ _ _ _)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execMremapRel_tracePrefix (s s' : State) (h : Arm64.execMremapRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execMremapRel AsmCore.execMremapRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execClockGettimeRel_tracePrefix (s s' : State) (h : Arm64.execClockGettimeRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execClockGettimeRel AsmCore.execClockGettimeRel at h
  dsimp only at h
  repeat (first
    | (subst h; exact .refl)
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (split at h))

private theorem execGetrandomRel_tracePrefix (s s' : State) (h : Arm64.execGetrandomRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execGetrandomRel AsmCore.execGetrandomRel at h
  dsimp only at h
  repeat (first
    | (subst h; exact .refl)
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execSchedGetaffinityRel_tracePrefix (s s' : State)
    (h : Arm64.execSchedGetaffinityRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execSchedGetaffinityRel Arm64.liftRel AsmCore.execSchedGetaffinityRel at h
  dsimp only at h
  repeat (first
    | (subst h; exact .refl)
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execPread64Rel_tracePrefix (s s' : State) (h : Arm64.execPread64Rel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execPread64Rel AsmCore.execPread64Rel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execGetdents64Rel_tracePrefix (s s' : State) (h : Arm64.execGetdents64Rel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execGetdents64Rel AsmCore.execGetdents64Rel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execReadlinkatRel_tracePrefix (s s' : State) (h : Arm64.execReadlinkatRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execReadlinkatRel AsmCore.execReadlinkatRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execPpollRel_tracePrefix (s s' : State) (h : Arm64.execPpollRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execPpollRel AsmCore.execPpollRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execEpollPwaitRel_tracePrefix (s s' : State) (h : Arm64.execEpollPwaitRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execEpollPwaitRel AsmCore.execEpollPwaitRel AsmCore.ValidEpollDelivery at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execConnectRel_tracePrefix (s s' : State) (h : Arm64.execConnectRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execConnectRel AsmCore.execConnectRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execSendtoRel_tracePrefix (s s' : State) (h : Arm64.execSendtoRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execSendtoRel AsmCore.execSendtoRel at h
  dsimp only at h
  repeat' (first
    | (subst h; repeat' (first | exact .refl | (with_reducible apply srTracePrefix_ite)))
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execRecvfromRel_tracePrefix (s s' : State) (h : Arm64.execRecvfromRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execRecvfromRel AsmCore.execRecvfromRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execGetsockoptRel_tracePrefix (s s' : State) (h : Arm64.execGetsockoptRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execGetsockoptRel AsmCore.execGetsockoptRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem execShutdownRel_tracePrefix (s s' : State) (h : Arm64.execShutdownRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execShutdownRel AsmCore.execShutdownRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists_tp h fun _ h => ?_)
    | (refine elim_rel_and_tp h fun h => ?_)
    | (split at h))

private theorem svcTrace_dispatch {table : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (ht : ∀ p ∈ table, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace)
    {s s' : State} (hd : Arm64.Syscall.dispatch table s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.Syscall.dispatch at hd
  cases hf : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none => rw [hf] at hd; subst hd; exact .refl
  | some p => rw [hf] at hd; exact ht p (List.mem_of_find?_eq_some hf) s s' hd

private theorem svcTrace_nil : ∀ p ∈ ([] : List (BitVec 64 × Arm64.Syscall.SyscallRel)),
    ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace := fun _ h => nomatch h

private theorem svcTrace_cons {nr : BitVec 64} {rel : Arm64.Syscall.SyscallRel}
    {rest : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (h1 : ∀ s s', rel s s' → TracePrefix s.os.trace s'.os.trace)
    (h2 : ∀ p ∈ rest, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace) :
    ∀ p ∈ (nr, rel) :: rest, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace := by
  intro p hp s s' hr
  cases hp with
  | head => exact h1 s s' hr
  | tail _ hmem => exact h2 p hmem s s' hr

private theorem svcTrace_append {xs ys : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (hx : ∀ p ∈ xs, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace)
    (hy : ∀ p ∈ ys, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace) :
    ∀ p ∈ xs ++ ys, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hx p h
  | inr h => exact hy p h

private theorem svcTrace_ofFn {f : State → State}
    (hf : ∀ s, TracePrefix s.os.trace (f s).os.trace) :
    ∀ s s', SvcRel.ofFn f s s' → TracePrefix s.os.trace s'.os.trace :=
  fun s _ h => h ▸ hf s

private theorem execRenameatCommon_tracePrefix (flags : BitVec 32)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    TracePrefix os.trace (AsmCore.execRenameatCommon flags abi args mem os).os.trace := by
  unfold AsmCore.execRenameatCommon; dsimp only
  repeat' (first
    | (with_reducible apply srTracePrefix_retVal)
    | (with_reducible apply srTracePrefix_retVal_setFs)
    | (with_reducible apply srTracePrefix_retVal_setFs_appendTrace)
    | (with_reducible apply srTracePrefix_trap)
    | (with_reducible apply srTracePrefix_ite)
    | split)

private theorem execFtruncate_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execFtruncate s).os.trace := by
  change TracePrefix s.os.trace (AsmCore.execFtruncate arm64Abi (arm64Args s) s.mem s.os).os.trace
  unfold AsmCore.execFtruncate; dsimp only
  cases s.os.rlimits.rlimFsize <;> dsimp only <;>
    repeat' (first
      | (with_reducible apply srTracePrefix_retVal)
      | (with_reducible apply srTracePrefix_retVal_setFs)
      | (with_reducible apply srTracePrefix_retVal_setFs_appendTrace)
      | (with_reducible apply srTracePrefix_trap)
      | (with_reducible apply srTracePrefix_ite)
      | split)
  · rename_i heq; exact tracePrefix_of_ite_opt_none heq
  · rename_i heq; exact tracePrefix_of_ite_opt_fsize heq

private theorem execFallocate_tracePrefix (s : State) :
    TracePrefix s.os.trace (Arm64.execFallocate s).os.trace := by
  change TracePrefix s.os.trace (AsmCore.execFallocate arm64Abi (arm64Args s) s.mem s.os).os.trace
  unfold AsmCore.execFallocate; dsimp only
  cases s.os.rlimits.rlimFsize <;> dsimp only <;>
    repeat' (first
      | (with_reducible apply srTracePrefix_retVal)
      | (with_reducible apply srTracePrefix_retVal_setFs)
      | (with_reducible apply srTracePrefix_retVal_setFs_appendTrace)
      | (with_reducible apply srTracePrefix_trap)
      | (with_reducible apply srTracePrefix_ite)
      | split)
  rename_i heq
  split at heq <;> cases heq
  exact fsizeExceededResult_tracePrefix s.mem s.os

private theorem execReadRel_tracePrefix (s s' : State) (h : Arm64.execReadRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.execReadRel AsmCore.execReadRel AsmCore.execDevUrandomReadRel at h
  dsimp only at h
  cases hlu : s.os.fs.lookupFd ((arm64Args s).a0.truncate 32) with
  | errno _ =>
    rw [hlu] at h; subst h; exact execRead_tracePrefix arm64Abi (arm64Args s) s.mem s.os
  | trap _ =>
    rw [hlu] at h; subst h; exact execRead_tracePrefix arm64Abi (arm64Args s) s.mem s.os
  | ok p =>
    rw [hlu] at h; rcases p with ⟨_, desc⟩; dsimp only at h
    split at h
    · repeat' (first
        | (subst h; exact .refl)
        | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
        | (refine elim_rel_exists_tp h fun _ h => ?_)
        | (refine elim_rel_and_tp h fun h => ?_))
    · subst h; exact execRead_tracePrefix arm64Abi (arm64Args s) s.mem s.os

private theorem svcTrace_stdioTable :
    ∀ p ∈ Arm64.Syscall.stdioTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons execReadRel_tracePrefix <|
  svcTrace_cons (svcTrace_ofFn fun s => execWrite_tracePrefix arm64Abi (arm64Args s) s.mem s.os) <|
  svcTrace_cons (svcTrace_ofFn fun s => execRwvCommon_tracePrefix execRead_tracePrefix true arm64Abi (arm64Args s) s.mem s.os) <|
  svcTrace_cons (svcTrace_ofFn fun s => execRwvCommon_tracePrefix execWrite_tracePrefix false arm64Abi (arm64Args s) s.mem s.os) <|
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) <|
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) svcTrace_nil

private theorem execMadviseRel_tracePrefix (s s' : State)
    (h : Arm64.liftRel AsmCore.execMadviseRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.liftRel AsmCore.execMadviseRel at h
  dsimp only at h
  refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_)
  · repeat' (first
      | (subst h; exact .refl)
      | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
      | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_)))
  · subst h
    unfold AsmCore.execMadvise; dsimp only
    repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)

private theorem execPrctlRel_tracePrefix (s s' : State)
    (h : Arm64.liftRel AsmCore.execPrctlRel s s') :
    TracePrefix s.os.trace s'.os.trace := by
  unfold Arm64.liftRel AsmCore.execPrctlRel at h
  dsimp only at h
  repeat' (first
    | (subst h; exact .refl)
    | (refine elim_rel_ite_tp h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or_tp h (fun h => ?_) (fun h => ?_))
    | (split at h))

private theorem svcTrace_overrideEntry {nr : BitVec 64} {h : Arm64.Syscall.SyscallRel}
    {t : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (hh : ∀ s s', h s s' → TracePrefix s.os.trace s'.os.trace)
    (ht : ∀ p ∈ t, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace) :
    ∀ p ∈ AsmCore.Syscall.overrideEntry nr h t, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace := by
  induction t with
  | nil => exact fun _ hp => nomatch hp
  | cons hd tl ih =>
    intro p hp
    cases hp with
    | head =>
      dsimp only []
      split
      · exact hh
      · exact ht hd (List.Mem.head tl)
    | tail _ hmem =>
      exact ih (fun q hq => ht q (List.Mem.tail hd hq)) p hmem

private theorem svcTrace_ofApply {f : State → AsmCore.SyscallResult}
    (hf : ∀ s, TracePrefix s.os.trace (f s).os.trace) :
    ∀ s s', SvcRel.ofFn (fun st => Arm64.applySyscallResult st (f st)) s s' →
      TracePrefix s.os.trace s'.os.trace :=
  fun s _ h => h ▸ hf s

private theorem svcTrace_fileIoOnlyTable :
    ∀ p ∈ Arm64.Syscall.fileIoOnlyTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execFcntl; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execIoctl; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execUnlinkat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_retVal_setFs_appendTrace) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofFn fun s => execRenameatCommon_tracePrefix 0#32 arm64Abi (arm64Args s) s.mem s.os) <|
  svcTrace_cons (svcTrace_ofFn execFtruncate_tracePrefix) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execFchdir; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofFn execOpenat_tracePrefix) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execClose; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execLseek; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons execPread64Rel_tracePrefix <|
  svcTrace_cons (svcTrace_ofFn fun s => execWriteCommon_tracePrefix true arm64Abi (arm64Args s) s.mem s.os) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execNewfstatat AsmCore.execFstat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execFstat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execFsync; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofFn fun s => execRenameatCommon_tracePrefix ((arm64Args s).a4.truncate 32) arm64Abi (arm64Args s) s.mem s.os) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execMkdirat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execSymlinkat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofFn execFallocate_tracePrefix) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execFchmod; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execFchmodat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons execGetdents64Rel_tracePrefix <|
  svcTrace_cons execReadlinkatRel_tracePrefix <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execUtimensat; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execStatx; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofFn execOpenat2_tracePrefix) svcTrace_nil

private theorem svcTrace_pollTable :
    ∀ p ∈ Arm64.Syscall.pollTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons execPpollRel_tracePrefix svcTrace_nil

private theorem svcTrace_eventpollTable :
    ∀ p ∈ Arm64.Syscall.eventpollTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execEventfd2; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execEpollCreate1; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execEpollCtl; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons execEpollPwaitRel_tracePrefix svcTrace_nil

private theorem svcTrace_allocTable :
    ∀ p ∈ Arm64.Syscall.allocTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_overrideEntry (svcTrace_ofFn fun s => by
    unfold Arm64.execMprotect; dsimp only
    have hsr : TracePrefix s.os.trace
        (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os).os.trace := by
      unfold AsmCore.execMprotect AsmCore.execMprotectMapped; dsimp only
      repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)
    split <;> exact hsr) <|
  svcTrace_cons (svcTrace_ofFn fun s => by
    unfold AsmCore.execBrk; dsimp only
    repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)) <|
  svcTrace_cons (svcTrace_ofFn execMunmap_tracePrefix) <|
  svcTrace_cons execMremapRel_tracePrefix <|
  svcTrace_cons execMmapRel_tracePrefix <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped; dsimp only
    repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)) <|
  svcTrace_cons execMadviseRel_tracePrefix svcTrace_nil

private theorem svcTrace_signalsTable :
    ∀ p ∈ Arm64.Syscall.signalsTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons (svcTrace_ofFn fun s => by
    unfold AsmCore.execTkill; dsimp only
    repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)) <|
  svcTrace_cons (svcTrace_ofFn fun s => by
    unfold AsmCore.execTgkill; dsimp only
    repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)) <|
  svcTrace_cons (svcTrace_ofFn fun s => by
    unfold AsmCore.execSigaltstack; dsimp only
    cases s.readReg64 Reg.x0 == 0#64
    · cases ((s.mem.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE) <;>
        repeat' (first | with_reducible apply srTracePrefix_ite | exact .refl)
    · repeat' (first | with_reducible apply srTracePrefix_ite | exact .refl)) <|
  svcTrace_cons (svcTrace_ofFn execRtSigaction_tracePrefix) <|
  svcTrace_cons (svcTrace_ofFn execRtSigprocmask_tracePrefix) svcTrace_nil

private theorem svcTrace_timeTable :
    ∀ p ∈ Arm64.Syscall.timeTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons execClockGettimeRel_tracePrefix svcTrace_nil

private theorem svcTrace_randomTable :
    ∀ p ∈ Arm64.Syscall.randomTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons execGetrandomRel_tracePrefix svcTrace_nil

private theorem svcTrace_miscTable :
    ∀ p ∈ Arm64.Syscall.miscTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) <|
  svcTrace_cons (svcTrace_ofFn fun s => by
    unfold AsmCore.execFutex; dsimp only
    repeat (first | with_reducible apply srTracePrefix_ite | exact .refl)) <|
  svcTrace_cons execSchedGetaffinityRel_tracePrefix <|
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) <|
  svcTrace_cons execPrctlRel_tracePrefix <|
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) <|
  svcTrace_cons (svcTrace_ofFn fun _ => .refl) svcTrace_nil

private theorem svcTrace_netTable :
    ∀ p ∈ Arm64.Syscall.netTable, ∀ s s', p.2 s s' → TracePrefix s.os.trace s'.os.trace :=
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execSocket; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons execConnectRel_tracePrefix <|
  svcTrace_cons execSendtoRel_tracePrefix <|
  svcTrace_cons execRecvfromRel_tracePrefix <|
  svcTrace_cons (svcTrace_ofApply fun s => by
    unfold AsmCore.execSetsockopt; dsimp only
    repeat' (first | (with_reducible apply srTracePrefix_retVal) | (with_reducible apply srTracePrefix_retVal_setFs) | (with_reducible apply srTracePrefix_trap) | (with_reducible apply srTracePrefix_ite) | split)) <|
  svcTrace_cons execGetsockoptRel_tracePrefix <|
  svcTrace_cons execShutdownRel_tracePrefix svcTrace_nil

private theorem evalSvcRel_standard_trace_prefix (s s' : State)
    (hsvc : evalSvcRel Arm64.Syscall.standard s s') :
    ∃ δ, s'.os.trace = s.os.trace ++ δ := by
  rcases hsvc with ⟨sRaw, sve', hsRaw, _, _, rfl⟩
  exact svcTrace_dispatch (s' := sRaw)
    (svcTrace_append
      (svcTrace_append
        (svcTrace_append
          (svcTrace_append
            (svcTrace_append
              (svcTrace_append
                (svcTrace_append
                  (svcTrace_append
                    (svcTrace_append svcTrace_stdioTable svcTrace_fileIoOnlyTable)
                    svcTrace_pollTable)
                  svcTrace_eventpollTable)
                svcTrace_allocTable)
              svcTrace_signalsTable)
            svcTrace_timeTable)
          svcTrace_randomTable)
        svcTrace_miscTable)
      svcTrace_netTable)
    hsRaw

/-- `Program.pureMem` satisfies OS-trace prefix monotonicity along every `MtStepU` transition:
    all pure AArch64 instructions preserve `s.os` identically, and every Linux syscall in
    `Syscall.standard` (plus every multi-threaded syscall in `MtSvcStep`) either preserves
    `os.trace` or appends new `TraceEvent`s at the end. -/
theorem osTracePrefixMono_pureMem : OsTracePrefixMono Program.pureMem :=
  osTracePrefixMono_of_pure_and_svc
    (fun inst s => congrArg LinuxOsState.trace (execInstPure_os inst s))
    evalSvcRel_standard_trace_prefix

/-- Prefix monotonicity lifts to reflexive-transitive `MtSteps prog`. -/
theorem mtSteps_os_trace_prefix {prog : Arm64.Program}
    (hmono : OsTracePrefixMono prog) {ms1 ms2 : MtState}
    (hsteps : MtSteps prog ms1 ms2) :
    ∃ δ, ms2.toLinuxOsState.trace = ms1.toLinuxOsState.trace ++ δ := by
  induction hsteps with
  | refl ms => exact ⟨[], (List.append_nil _).symm⟩
  | step h1 _ ih =>
    rcases hmono _ _ h1 with ⟨δ1, hδ1⟩
    rcases ih with ⟨δ2, hδ2⟩
    exact ⟨δ1 ++ δ2, by rw [hδ2, hδ1, List.append_assoc]⟩

/-- Prefix monotonicity of projected traces along `MtSteps prog`. -/
theorem mtSteps_projectTrace_prefix {prog : Arm64.Program} {Ev Out : Type}
    (obs : ProcessObserver Ev Out) (hmono : OsTracePrefixMono prog)
    {ms1 ms2 : MtState} (hsteps : MtSteps prog ms1 ms2) :
    ∃ δ, obs.projectTrace ms2.toLinuxOsState.trace =
      obs.projectTrace ms1.toLinuxOsState.trace ++ δ := by
  rcases mtSteps_os_trace_prefix hmono hsteps with ⟨δ, hδ⟩
  exact ⟨obs.projectTrace δ, by rw [hδ, projectTrace_append]⟩

/-- Stutter-bounded forward simulation relation from implementation `msB` to specification `msA`
    with natural-number stutter measure `k`. Every implementation step either advances `msA` by
    one or more `MtStepU` steps (resetting `k` arbitrarily) or keeps `msA` unchanged while
    strictly decreasing `k`. -/
structure StutterSimRel (prog : Arm64.Program) {Ev Out : Type}
    (obs : ProcessObserver Ev Out) where
  /-- Simulation relation `rel msB msA k`. -/
  rel : MtState → MtState → Nat → Prop
  /-- Related states agree on their projected OS trace. -/
  trace_eq : ∀ msB msA k, rel msB msA k →
    obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace
  /-- Implementation states in the simulation relation never fault, panic, halt, or get stuck. -/
  not_wrong : ∀ msB msA k, rel msB msA k →
    ¬ IsWrongMachineState arm64Machine prog msB
  /-- Terminated implementation states are matched by `MtSteps prog msA msA'` terminating with
      identical projected trace and projected outcome. -/
  term_sim : ∀ msB msA k outB, rel msB msA k →
    ProcessTerminatedOutcome msB outB →
    ∃ msA' outA,
      MtSteps prog msA msA' ∧
      ProcessTerminatedOutcome msA' outA ∧
      obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msB.toLinuxOsState.trace ∧
      obs.outcome outA = obs.outcome outB
  /-- OOM implementation states are matched by `MtSteps prog msA msA'` stopping with
      `.OutOfMemory` and identical projected trace. -/
  oom_sim : ∀ msB msA k, rel msB msA k →
    msB.procStatus = .OutOfMemory →
    ∃ msA',
      MtSteps prog msA msA' ∧
      msA'.procStatus = .OutOfMemory ∧
      obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msB.toLinuxOsState.trace
  /-- Stutter-bounded step simulation: every `MtStepU prog msB msB'` either matches
      `MtStepsPlus prog msA msA'` or stutters at `msA` with `k' < k`. -/
  step_sim : ∀ msB msB' msA k, rel msB msA k →
    MtStepU prog msB msB' →
    (∃ msA' k', MtStepsPlus prog msA msA' ∧ rel msB' msA' k') ∨
    (∃ k', k' < k ∧ rel msB' msA k')

private theorem stutterSim_steps {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    {msB0 msBf msA0 : MtState} {k0 : Nat}
    (hsteps : MtSteps prog msB0 msBf) (hrel : sim.rel msB0 msA0 k0) :
    ∃ msAf kf, MtSteps prog msA0 msAf ∧ sim.rel msBf msAf kf := by
  induction hsteps generalizing msA0 k0 with
  | refl => exact ⟨msA0, k0, .refl _, hrel⟩
  | step h1 _ ih =>
    rcases sim.step_sim _ _ _ _ hrel h1 with ⟨msA1, k1, hplus, hrel1⟩ | ⟨k1, _, hrel1⟩
    · rcases ih hrel1 with ⟨msAf, kf, hrest, hrelf⟩
      exact ⟨msAf, kf, mtSteps_trans (mtStepsPlus_to_steps hplus) hrest, hrelf⟩
    · exact ih hrel1

private theorem stutterSim_advance {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    {runB : Nat → MtState} (hrunB : ∀ n, MtStepU prog (runB n) (runB (n + 1)))
    {n : Nat} {msA : MtState} {k : Nat}
    (hrel : sim.rel (runB n) msA k) :
    ∃ d msA' k', 0 < d ∧ MtStepsPlus prog msA msA' ∧ sim.rel (runB (n + d)) msA' k' := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    rcases sim.step_sim _ _ _ _ hrel (hrunB n) with ⟨msA', k', hplus, hrel'⟩ | ⟨k', hlt, hrel'⟩
    · exact ⟨1, msA', k', Nat.zero_lt_one, hplus, hrel'⟩
    · obtain ⟨d, msA', k'', hd, hplus, hrel''⟩ := ih k' hlt (n := n + 1) hrel'
      refine ⟨d + 1, msA', k'', Nat.succ_pos d, hplus, ?_⟩
      rwa [show n + (d + 1) = n + 1 + d by omega]

private theorem mtSteps_to_segment {prog : Arm64.Program} {a b : MtState}
    (h : MtSteps prog a b) :
    ∃ (len : Nat) (seg : Nat → MtState),
      seg 0 = a ∧ seg len = b ∧
      ∀ i, i < len → MtStepU prog (seg i) (seg (i + 1)) := by
  induction h with
  | refl ms => exact ⟨0, fun _ => ms, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | @step ms1 ms2 ms3 h1 _ ih =>
    rcases ih with ⟨len, seg, h0, hend, hstep⟩
    refine ⟨len + 1, fun i => match i with | 0 => ms1 | j + 1 => seg j, rfl, hend, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [h0] using h1
    | succ j => exact hstep j (Nat.lt_of_succ_lt_succ hi)

private theorem mtStepsPlus_to_segment {prog : Arm64.Program} {a b : MtState}
    (h : MtStepsPlus prog a b) :
    ∃ (len : Nat) (seg : Nat → MtState),
      0 < len ∧ seg 0 = a ∧ seg len = b ∧
      ∀ i, i < len → MtStepU prog (seg i) (seg (i + 1)) := by
  rcases h with ⟨ms', h1, hrest⟩
  rcases mtSteps_to_segment hrest with ⟨len, seg, h0, hend, hstep⟩
  refine ⟨len + 1, fun i => match i with | 0 => a | j + 1 => seg j,
    Nat.succ_pos len, rfl, hend, ?_⟩
  intro i hi
  cases i with
  | zero => simpa [h0] using h1
  | succ j => exact hstep j (Nat.lt_of_succ_lt_succ hi)

private theorem mtSteps_of_run {prog : Arm64.Program} {run : Nat → MtState}
    (hrun : ∀ n, MtStepU prog (run n) (run (n + 1))) {a b : Nat} (hab : a ≤ b) :
    MtSteps prog (run a) (run b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d generalizing a with
  | zero => exact .refl _
  | succ d ih =>
    have hstep := hrun a
    have hrest := ih (a := a + 1)
    rw [show a + 1 + d = a + (d + 1) by omega] at hrest
    exact .step hstep hrest

private structure SyncPoint {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    (runB : Nat → MtState) where
  idx : Nat
  msA : MtState
  k   : Nat
  rel : sim.rel (runB idx) msA k

private noncomputable def nextSyncPoint {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    {runB : Nat → MtState} (hrunB : ∀ n, MtStepU prog (runB n) (runB (n + 1)))
    (sp : SyncPoint sim runB) :
    { sp' : SyncPoint sim runB // sp.idx < sp'.idx ∧ MtStepsPlus prog sp.msA sp'.msA } :=
  let hex := stutterSim_advance sim hrunB sp.rel
  let d := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let msA' := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let k' := Classical.choose h2
  let h3 := Classical.choose_spec h2
  ⟨⟨sp.idx + d, msA', k', h3.2.2⟩, Nat.lt_add_of_pos_right h3.1, h3.2.1⟩

private noncomputable def syncSeq {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    {runB : Nat → MtState} (hrunB : ∀ n, MtStepU prog (runB n) (runB (n + 1)))
    (sp0 : SyncPoint sim runB) : Nat → SyncPoint sim runB
  | 0 => sp0
  | m + 1 => (nextSyncPoint sim hrunB (syncSeq sim hrunB sp0 m)).val

private theorem syncSeq_step {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    {runB : Nat → MtState} (hrunB : ∀ n, MtStepU prog (runB n) (runB (n + 1)))
    (sp0 : SyncPoint sim runB) (m : Nat) :
    (syncSeq sim hrunB sp0 m).idx < (syncSeq sim hrunB sp0 (m + 1)).idx ∧
    MtStepsPlus prog (syncSeq sim hrunB sp0 m).msA (syncSeq sim hrunB sp0 (m + 1)).msA :=
  (nextSyncPoint sim hrunB (syncSeq sim hrunB sp0 m)).property

private theorem strictly_inc_ge {f : Nat → Nat} (hinc : ∀ m, f m < f (m + 1)) :
    ∀ m, m ≤ f m := by
  intro m
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hinc m))

private theorem strictly_inc_mono {f : Nat → Nat} (hinc : ∀ m, f m < f (m + 1)) :
    ∀ {a b}, a ≤ b → f a ≤ f b := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (hinc (a + d)))

private def cumPos (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cumPos len m + len m

private theorem cumPos_strict_inc {len : Nat → Nat} (hlen : ∀ m, 0 < len m) (m : Nat) :
    cumPos len m < cumPos len (m + 1) := by
  change cumPos len m < cumPos len m + len m
  exact Nat.lt_add_of_pos_right (hlen m)

private def findSeg (len : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | j + 1 =>
    let p := findSeg len j
    if p.2 + 1 < len p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private theorem findSeg_spec {len : Nat → Nat} (hlen : ∀ m, 0 < len m) (j : Nat) :
    (findSeg len j).2 < len (findSeg len j).1 ∧
    cumPos len (findSeg len j).1 + (findSeg len j).2 = j := by
  induction j with
  | zero => exact ⟨hlen 0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨h1, h2⟩
    dsimp only [findSeg]
    split
    · next hlt =>
      exact ⟨hlt, by dsimp only; omega⟩
    · next hge =>
      have heq : (findSeg len j).2 + 1 = len (findSeg len j).1 := by omega
      refine ⟨hlen _, ?_⟩
      change cumPos len (findSeg len j).1 + len (findSeg len j).1 + 0 = j + 1
      omega

private theorem findSeg_unique {len : Nat → Nat} (hlen : ∀ m, 0 < len m)
    {m1 off1 m2 off2 : Nat}
    (ho1 : off1 < len m1) (ho2 : off2 < len m2)
    (heq : cumPos len m1 + off1 = cumPos len m2 + off2) :
    m1 = m2 ∧ off1 = off2 := by
  have hm : m1 = m2 := Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : cumPos len (m1 + 1) ≤ cumPos len m2 :=
        strictly_inc_mono (cumPos_strict_inc hlen) (Nat.succ_le_of_lt hlt)
      change cumPos len m1 + len m1 ≤ cumPos len m2 at hle
      omega
    · have hle : cumPos len (m2 + 1) ≤ cumPos len m1 :=
        strictly_inc_mono (cumPos_strict_inc hlen) (Nat.succ_le_of_lt hgt)
      change cumPos len m2 + len m2 ≤ cumPos len m1 at hle
      omega
  subst hm
  exact ⟨rfl, by omega⟩

private theorem findSeg_at_cumPos {len : Nat → Nat} (hlen : ∀ m, 0 < len m) (m : Nat) :
    findSeg len (cumPos len m) = (m, 0) := by
  have hs := findSeg_spec hlen (cumPos len m)
  have hu := findSeg_unique hlen hs.1 (hlen m) (by simpa using hs.2)
  exact Prod.ext hu.1 hu.2

private theorem stutterSim_extract_infinite_run {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out} (sim : StutterSimRel prog obs)
    {runB : Nat → MtState} {ms0A : MtState} {k0 : Nat}
    (hrunB : ∀ n, MtStepU prog (runB n) (runB (n + 1)))
    (hrel0 : sim.rel (runB 0) ms0A k0) :
    ∃ (runA : Nat → MtState) (idx pos : Nat → Nat),
      runA 0 = ms0A ∧
      (∀ j, MtStepU prog (runA j) (runA (j + 1))) ∧
      idx 0 = 0 ∧ pos 0 = 0 ∧
      (∀ m, idx m < idx (m + 1)) ∧
      (∀ m, pos m < pos (m + 1)) ∧
      (∀ m, obs.projectTrace (runA (pos m)).toLinuxOsState.trace =
            obs.projectTrace (runB (idx m)).toLinuxOsState.trace) := by
  let sp0 : SyncPoint sim runB := ⟨0, ms0A, k0, hrel0⟩
  let S := syncSeq sim hrunB sp0
  have hS : ∀ m, (S m).idx < (S (m + 1)).idx ∧ MtStepsPlus prog (S m).msA (S (m + 1)).msA :=
    syncSeq_step sim hrunB sp0
  let hexSeg := fun m => mtStepsPlus_to_segment (hS m).2
  let len : Nat → Nat := fun m => Classical.choose (hexSeg m)
  let seg : Nat → Nat → MtState := fun m => Classical.choose (Classical.choose_spec (hexSeg m))
  have hseg : ∀ m, 0 < len m ∧ seg m 0 = (S m).msA ∧ seg m (len m) = (S (m + 1)).msA ∧
      ∀ i, i < len m → MtStepU prog (seg m i) (seg m (i + 1)) :=
    fun m => Classical.choose_spec (Classical.choose_spec (hexSeg m))
  have hlen : ∀ m, 0 < len m := fun m => (hseg m).1
  let runA : Nat → MtState := fun j => seg (findSeg len j).1 (findSeg len j).2
  let idx : Nat → Nat := fun m => (S m).idx
  let pos : Nat → Nat := cumPos len
  refine ⟨runA, idx, pos, ?_, ?_, rfl, rfl, fun m => (hS m).1, cumPos_strict_inc hlen, ?_⟩
  · exact (hseg 0).2.1
  · intro j
    have hs := findSeg_spec hlen j
    dsimp only [runA, findSeg]
    split
    · next hlt => exact (hseg _).2.2.2 _ hs.1
    · next hge =>
      have heq : (findSeg len j).2 + 1 = len (findSeg len j).1 := by omega
      have hst := (hseg (findSeg len j).1).2.2.2 (findSeg len j).2 hs.1
      rw [heq, (hseg _).2.2.1, ← (hseg ((findSeg len j).1 + 1)).2.1] at hst
      exact hst
  · intro m
    have hfp := findSeg_at_cumPos hlen m
    have hrun_pos : runA (pos m) = (S m).msA := by
      dsimp only [runA, pos]
      rw [hfp]
      exact (hseg m).2.1
    rw [hrun_pos]
    exact (sim.trace_eq _ _ _ (S m).rel).symm

private theorem prefix_of_range_map {α : Type} {f : Nat → α} {l1 l2 : List α}
    (hpref : ∃ δ, l2 = l1 ++ δ)
    (hmap : l2 = (List.range l2.length).map f) :
    l1 = (List.range l1.length).map f := by
  rcases hpref with ⟨δ, rfl⟩
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi_app : i < (l1 ++ δ).length := by simp; omega
    have hget := congrArg (fun l => l[i]?) hmap
    rw [List.getElem?_eq_getElem hi_app, List.getElem_append_left hi1] at hget
    have hi_map : i < ((List.range (l1 ++ δ).length).map f).length := by simp; omega
    rw [List.getElem?_eq_getElem hi_map, List.getElem_map, List.getElem_range] at hget
    have hval : l1[i] = f i := Option.some.inj hget
    rw [hval, List.getElem_map, List.getElem_range]

private theorem prefix_sandwich_eq {α : Type} {a b c : List α}
    (h1 : ∃ δ1, b = a ++ δ1) (h2 : ∃ δ2, c = b ++ δ2) (hac : a = c) :
    b = a := by
  rcases h1 with ⟨δ1, rfl⟩
  rcases h2 with ⟨δ2, h2⟩
  subst hac
  have hlen : a.length = a.length + δ1.length + δ2.length := by
    have := congrArg List.length h2
    simp only [List.length_append] at this
    exact this
  have hδ1 : δ1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hδ1]

private theorem exists_bracket {pos : Nat → Nat} (h0 : pos 0 = 0)
    (hinc : ∀ m, pos m < pos (m + 1)) (j : Nat) :
    ∃ m, pos m ≤ j ∧ j < pos (m + 1) := by
  induction j with
  | zero => exact ⟨0, by omega, by have := hinc 0; omega⟩
  | succ j ih =>
    rcases ih with ⟨m, hlo, hhi⟩
    by_cases hlt : j + 1 < pos (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · exact ⟨m + 1, by omega, by have := hinc (m + 1); omega⟩

/-- **Operational Stutter-Bounded Forward Simulation Soundness (`processRefines_of_stutterSim`)**:
    Given a stutter-bounded forward simulation `sim : StutterSimRel prog obs`, OS-trace prefix
    monotonicity `hmono : OsTracePrefixMono prog`, and initial simulation witness
    `∃ k0, sim.rel ms0B ms0A k0`, concludes full CompCert-style 5-case `ProcessRefines`
    covering `.wrong`, `.terminates`, `.oom`, `.reacts`, and `.diverges`. -/
theorem processRefines_of_stutterSim {prog : Arm64.Program} {Ev Out : Type}
    {obs : ProcessObserver Ev Out}
    (sim : StutterSimRel prog obs)
    (hmono : OsTracePrefixMono prog)
    {ms0B ms0A : MtState}
    (hinit : ∃ k0, sim.rel ms0B ms0A k0) :
    Arm64.Process.ProcessRefines prog obs ms0B ms0A := by
  rcases hinit with ⟨k0, hrel0⟩
  intro _hNoWrongA
  have hNoWrongB : ¬ ∃ tr, MachineHasBehavior arm64Machine prog obs ms0B (.wrong tr) := by
    rintro ⟨tr, sfB, hstepsB, hwrongB, _⟩
    obtain ⟨sfA, kf, _, hrelf⟩ := stutterSim_steps sim hstepsB hrel0
    exact sim.not_wrong sfB sfA kf hrelf hwrongB
  refine ⟨hNoWrongB, fun beh hbehB => ?_⟩
  cases beh with
  | wrong tr =>
    exact False.elim (hNoWrongB ⟨tr, hbehB⟩)
  | terminates tr out =>
    rcases hbehB with ⟨sfB, rawOutB, hstepsB, htermB, htrB, houtB⟩
    obtain ⟨msA_mid, kf, hstepsA1, hrelf⟩ := stutterSim_steps sim hstepsB hrel0
    obtain ⟨sfA, rawOutA, hstepsA2, htermA, htrA, houtA⟩ := sim.term_sim _ _ _ _ hrelf htermB
    exact ⟨sfA, rawOutA, mtSteps_trans hstepsA1 hstepsA2, htermA, htrA.trans htrB, houtA.trans houtB⟩
  | oom tr =>
    rcases hbehB with ⟨sfB, hstepsB, hoomB, htrB⟩
    obtain ⟨msA_mid, kf, hstepsA1, hrelf⟩ := stutterSim_steps sim hstepsB hrel0
    obtain ⟨sfA, hstepsA2, hoomA, htrA⟩ := sim.oom_sim _ _ _ hrelf hoomB
    exact ⟨sfA, mtSteps_trans hstepsA1 hstepsA2, hoomA, htrA.trans htrB⟩
  | reacts stream =>
    rcases hbehB with ⟨runB, hrunB0, hrunBstep, hrunBpref, hrunBgrows⟩
    have hrelB0 : sim.rel (runB 0) ms0A k0 := hrunB0 ▸ hrel0
    obtain ⟨runA, idx, pos, hrunA0, hrunAstep, hidx0, hpos0, hidxInc, hposInc, hsyncTr⟩ :=
      stutterSim_extract_infinite_run sim hrunBstep hrelB0
    refine ⟨runA, hrunA0, hrunAstep, ?_, ?_⟩
    · intro j
      obtain ⟨m, _, hlt⟩ := exists_bracket hpos0 hposInc j
      have hstepsA : MtSteps prog (runA j) (runA (pos (m + 1))) :=
        mtSteps_of_run hrunAstep (Nat.le_of_lt hlt)
      have hprefA := mtSteps_projectTrace_prefix obs hmono hstepsA
      have hmap_hi :
          obs.projectTrace (runA (pos (m + 1))).toLinuxOsState.trace =
          (List.range (obs.projectTrace (runA (pos (m + 1))).toLinuxOsState.trace).length).map stream := by
        rw [hsyncTr (m + 1)]
        exact hrunBpref (idx (m + 1))
      exact prefix_of_range_map hprefA hmap_hi
    · intro k
      obtain ⟨n, hkn⟩ := hrunBgrows k
      have hn_le_idx : n ≤ idx n := strictly_inc_ge hidxInc n
      have hstepsB : MtSteps prog (runB n) (runB (idx n)) :=
        mtSteps_of_run hrunBstep hn_le_idx
      obtain ⟨δ, hδ⟩ := mtSteps_projectTrace_prefix obs hmono hstepsB
      refine ⟨pos n, ?_⟩
      change k ≤ (obs.projectTrace (runA (pos n)).toLinuxOsState.trace).length
      rw [hsyncTr n, hδ, List.length_append]
      exact Nat.le_trans hkn (Nat.le_add_right _ _)
  | diverges tr =>
    rcases hbehB with ⟨runB, hrunB0, hrunBstep, N, hstabB⟩
    have hrelB0 : sim.rel (runB 0) ms0A k0 := hrunB0 ▸ hrel0
    obtain ⟨runA, idx, pos, hrunA0, hrunAstep, hidx0, hpos0, hidxInc, hposInc, hsyncTr⟩ :=
      stutterSim_extract_infinite_run sim hrunBstep hrelB0
    refine ⟨runA, hrunA0, hrunAstep, pos N, fun j hj => ?_⟩
    obtain ⟨m, hlo, hhi⟩ := exists_bracket hpos0 hposInc j
    have hNm : N ≤ m := Classical.byContradiction fun hlt => by
      have hm_lt_N : m + 1 ≤ N := Nat.not_le.mp hlt
      have hpos_le : pos (m + 1) ≤ pos N := strictly_inc_mono hposInc hm_lt_N
      omega
    have htr_m : obs.projectTrace (runA (pos m)).toLinuxOsState.trace = tr := by
      rw [hsyncTr m]
      exact hstabB (idx m) (Nat.le_trans hNm (strictly_inc_ge hidxInc m))
    have htr_m1 : obs.projectTrace (runA (pos (m + 1))).toLinuxOsState.trace = tr := by
      rw [hsyncTr (m + 1)]
      exact hstabB (idx (m + 1))
        (Nat.le_trans (Nat.le_trans hNm (Nat.le_succ m)) (strictly_inc_ge hidxInc (m + 1)))
    have hp1 := mtSteps_projectTrace_prefix obs hmono (mtSteps_of_run hrunAstep hlo)
    have hp2 := mtSteps_projectTrace_prefix obs hmono (mtSteps_of_run hrunAstep (Nat.le_of_lt hhi))
    rw [htr_m] at hp1
    rw [htr_m1] at hp2
    exact prefix_sandwich_eq hp1 hp2 rfl

/-! ## Part 2: Iris `SpecState`-Coupled Refinement Program Logic (`wpRef`) -/

/-- Simulation witness function choosing the next specification state and stutter budget
    `(msA', k')` for each implementation step `MtStep prog msB tid msB'` from `(msA, k)`.
    Strictly an untrusted proof-side parameter — never appears in `ProcessRefines` or `ElfRefines`. -/
abbrev RefStepSpec := MtState → Tid → MtState → MtState → Nat → MtState × Nat

/-- Stopping-state simulation condition (`RefStopSim prog obs msB msA`): either `msB` terminated
    with a matching `MtSteps` run of `msA`, or `msB` stopped with `.OutOfMemory` matched by `msA`. -/
def RefStopSim (prog : Arm64.Program) {Ev Out : Type}
    (obs : ProcessObserver Ev Out) (msB msA : MtState) : Prop :=
  (∃ outB, ProcessTerminatedOutcome msB outB ∧
    ∃ msA' outA,
      MtSteps prog msA msA' ∧
      ProcessTerminatedOutcome msA' outA ∧
      obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msB.toLinuxOsState.trace ∧
      obs.outcome outA = obs.outcome outB) ∨
  (msB.procStatus = .OutOfMemory ∧
    ∃ msA',
      MtSteps prog msA msA' ∧
      msA'.procStatus = .OutOfMemory ∧
      obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msB.toLinuxOsState.trace)

/-- Running-or-stopped simulation condition (`msB.procStatus = .Running ∨ RefStopSim ...`). -/
abbrev RefRunningOrSim (prog : Arm64.Program) {Ev Out : Type}
    (obs : ProcessObserver Ev Out) (msB msA : MtState) : Prop :=
  msB.procStatus = .Running ∨ RefStopSim prog obs msB msA

/-- Deadlock-stutter matching condition: if `msB` is alive with zero runnable threads and at least
    one thread blocked in `FUTEX_WAIT`, then `msA` can take a non-empty stutter loop
    `MtStepsPlus prog msA msA`. Automatically vacuously true whenever any thread is runnable. -/
def RefDeadlockSim (prog : Arm64.Program) (msB msA : MtState) : Prop :=
  msB.shared.groupExit = none →
  (∀ t ts, msB.threads t = some ts → ts.isRunnable = false) →
  (∃ t ts uaddr, msB.threads t = some ts ∧ ts.status = .Running ∧ ts.futexWait = some uaddr) →
  MtStepsPlus prog msA msA

theorem refDeadlockSim_of_runnable {prog : Arm64.Program} {msB msA : MtState}
    {t : Tid} {ts : ThreadState}
    (hts : msB.threads t = some ts) (hrun : ts.status = .Running) (haw : ts.futexWait = none) :
    RefDeadlockSim prog msB msA := by
  intro _ hnone _
  have h := hnone t ts hts
  unfold ThreadState.isRunnable at h
  rw [hrun, haw] at h
  exact absurd h (by decide)

theorem refDeadlockSim_of_groupExit {prog : Arm64.Program} {msB msA : MtState}
    {st : ExecStatus} (hge : msB.shared.groupExit = some st) :
    RefDeadlockSim prog msB msA := by
  intro hnone _ _
  rw [hge] at hnone
  cases hnone

/-- Fixed-spec-state Iris refinement state interpretation `MtRefStateInterpAt`:
    couples `MtStateInterpStop prog (fun m _ => RefStopSim prog obs m msA) msB tr` with
    the authoritative specification state `ownSpecStateAuth msA k`, projected trace agreement,
    and deadlock simulation. -/
def MtRefStateInterpAt {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (msB : GhostMtState) (msA : MtState) (k : Nat) (tr : List Arm64.Effect) : MtIPropFor Extra :=
  iprop(
    MtStateInterpStop prog (fun m _ => RefStopSim prog obs m msA) msB tr ∗
    ownSpecStateAuth msA k ∗
    ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
    ⌜RefDeadlockSim prog msB.ms msA⌝
  )

/-- Existentially packaged Iris refinement state interpretation `MtRefStateInterp prog obs msB tr`. -/
def MtRefStateInterp {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (msB : GhostMtState) (tr : List Arm64.Effect) : MtIPropFor Extra :=
  iprop(∃ (msA : MtState) (k : Nat), MtRefStateInterpAt prog obs msB msA k tr)

/-- Refinement thread continuation for `ThreadNextU`:
    - `.done`: `emp`,
    - `.runnable pc'`: `W tid E pc'`,
    - `.blocked pc' rb'`: supports both normal `FUTEX_WAKE` resumption (left conjunct) and
      spurious `FUTEX_WAIT` wakeup with a stutter-bounded spec update (right conjunct). -/
def threadContRefOf {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (W : WpCarrier Extra) (tid : Tid) (E : CoPset) :
    ThreadNextU → MtIPropFor Extra
  | .done => iprop(emp)
  | .runnable pc' => W tid E pc'
  | .blocked pc' rb' =>
    iprop(
      (ownMtFrag (atTid tid (fragRegs { rb' with x0 := 0#64 })) -∗ W tid E (pc' + 4#64)) ∧
      (∀ (msB : GhostMtState) (os : Tid) (msB'_raw msA : MtState) (k : Nat),
        ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝ -∗
        ownMtFrag (atTid tid (fragRegs { rb' with x0 := 0#64 })) -∗
        ownSpecStateAuth msA k -∗
        |={⊤, ⊤}=> (
          ⌜MtStepsPlus prog msA (stepSpec msB.ms os msB'_raw msA k).1 ∨
            ((stepSpec msB.ms os msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os msB'_raw msA k).2 < k)⌝ ∗
          ⌜obs.projectTrace msB'_raw.toLinuxOsState.trace =
            obs.projectTrace (stepSpec msB.ms os msB'_raw msA k).1.toLinuxOsState.trace⌝ ∗
          ownSpecStateAuth (stepSpec msB.ms os msB'_raw msA k).1 (stepSpec msB.ms os msB'_raw msA k).2 ∗
          W tid E (pc' + 4#64))))

/-- Refinement thread continuation evaluated at `threadNextU ms' tid`. -/
def threadContRef {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (W : WpCarrier Extra) (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    MtIPropFor Extra :=
  threadContRefOf prog obs stepSpec W tid E (threadNextU ms' tid)

/-- Single-step atomic refinement WP modality `wpOneStepRef`:
    opens mask `E` to `∅`, checks `ThreadCanStepOrDoneU`, and for every `MtStep prog msB.ms os msB'_raw`,
    behind `▷` and minting `£ 1`, chooses an updated `msB' : GhostMtState` matching `msB'_raw` and
    `GhostMtStepRel msB msB' tid`, transitions `ownSpecStateAuth msA k` to
    `stepSpec msB.ms os msB'_raw msA k = (msA', k')` satisfying
    `MtStepsPlus prog msA msA' ∨ (msA' = msA ∧ k' < k)`, re-establishes `MtRefStateInterpAt`, and
    produces `Post (threadNextU msB' tid)`. -/
def wpOneStepRef {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∀ (msB : GhostMtState) (msA : MtState) (k : Nat) (tr : List Arm64.Effect),
    MtRefStateInterpAt prog obs msB msA k tr -∗
    ⌜∀ ts, msB.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
    |={E, ∅}=> (
      ⌜ThreadCanStepOrDoneU prog msB tid⌝ ∗
      ∀ (os : Tid) (msB'_raw : MtState), ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝ -∗
        ▷ (£ 1 -∗
          |={∅, E}=> (
            ∃ msB' : GhostMtState,
              ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
              ⌜MtStepsPlus prog msA (stepSpec msB.ms os msB'_raw msA k).1 ∨
                ((stepSpec msB.ms os msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os msB'_raw msA k).2 < k)⌝ ∗
              MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os msB'_raw msA k).1
                (stepSpec msB.ms os msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
              Post (threadNextU msB' tid) ∗
              wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
              (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp msB' msB.nextTid ⊤
               else iprop(emp))))))

/-- Contractive fixed-point operator `wpRefPre` for the Iris refinement weakest precondition. -/
def wpRefPre {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (W : WpCarrier Extra) : WpCarrier Extra :=
  fun tid E pc => wpOneStepRef prog obs stepSpec W tid E pc (threadContRefOf prog obs stepSpec W tid E)

private theorem threadContRefOf_ne {Extra : Nat → Iris.GFunctor} {n : Nat}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {W1 W2 : WpCarrier Extra}
    (h : W1 ≡{n}≡ W2) (tid : Tid) (E : CoPset) (tn : ThreadNextU) :
    threadContRefOf prog obs stepSpec W1 tid E tn ≡{n}≡
      threadContRefOf prog obs stepSpec W2 tid E tn := by
  cases tn with
  | done => exact .rfl
  | runnable pc' => exact h tid E pc'
  | blocked pc' rb' =>
    refine Iris.BI.and_ne.ne (Iris.BI.wand_ne.ne .rfl (h tid E (pc' + 4#64))) ?_
    refine Iris.BI.forall_ne fun msB => Iris.BI.forall_ne fun os => Iris.BI.forall_ne fun msB'_raw =>
      Iris.BI.forall_ne fun msA => Iris.BI.forall_ne fun k => ?_
    refine Iris.BI.wand_ne.ne .rfl (Iris.BI.wand_ne.ne .rfl (Iris.BI.wand_ne.ne .rfl ?_))
    refine fupd_ne.ne ?_
    exact Iris.BI.sep_ne.ne .rfl (Iris.BI.sep_ne.ne .rfl (Iris.BI.sep_ne.ne .rfl (h tid E (pc' + 4#64))))

private theorem threadContRef_ne {Extra : Nat → Iris.GFunctor} {n : Nat}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {W1 W2 : WpCarrier Extra}
    (h : W1 ≡{n}≡ W2) (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadContRef prog obs stepSpec W1 ms' tid E ≡{n}≡
      threadContRef prog obs stepSpec W2 ms' tid E :=
  threadContRefOf_ne h tid E (threadNextU ms' tid)

instance wpRefPre_contractive {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) :
    OFE.Contractive (wpRefPre (Extra := Extra) prog obs stepSpec) where
  distLater_dist {n W1 W2} h tid E pc := by
    unfold wpRefPre wpOneStepRef
    refine Iris.BI.forall_ne fun msB => Iris.BI.forall_ne fun msA =>
      Iris.BI.forall_ne fun k => Iris.BI.forall_ne fun tr => ?_
    refine Iris.BI.wand_ne.ne .rfl (Iris.BI.wand_ne.ne .rfl ?_)
    refine fupd_ne.ne (Iris.BI.sep_ne.ne .rfl (Iris.BI.forall_ne fun os => Iris.BI.forall_ne fun msB'_raw => ?_))
    refine Iris.BI.wand_ne.ne .rfl ?_
    apply (OFE.Contractive.distLater_dist (f := BIBase.later (PROP := MtIPropFor Extra)))
    intro m hm
    have hW : W1 ≡{m}≡ W2 := h m hm
    refine Iris.BI.wand_ne.ne .rfl (fupd_ne.ne (Iris.BI.exists_ne fun msB' => ?_))
    refine Iris.BI.sep_ne.ne .rfl (Iris.BI.sep_ne.ne .rfl (Iris.BI.sep_ne.ne .rfl
      (Iris.BI.sep_ne.ne (threadContRef_ne hW msB' tid E)
        (Iris.BI.sep_ne.ne .rfl ?_))))
    split
    · exact threadContRef_ne hW msB' msB.nextTid ⊤
    · exact .rfl

/-- Iris `SpecState`-coupled refinement weakest precondition (`wpRef`), defined as the Banach
    fixed point (`Iris.fixpoint`) of the contractive operator `wpRefPre`. -/
def wpRef {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) : WpCarrier Extra :=
  Iris.fixpoint (wpRefPre (Extra := Extra) prog obs stepSpec)

/-! ## Part 3: Refinement WP Structural, Invariant & Stepping Rules -/

/-- Unfolding fixed-point equation for `wpRef`. -/
theorem wpRef_unfold {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpRef (Extra := Extra) prog obs stepSpec tid E pc =
      wpRefPre prog obs stepSpec (wpRef prog obs stepSpec) tid E pc := by
  unfold wpRef
  have h := Iris.fixpoint_unfold (f := ⟨wpRefPre (Extra := Extra) prog obs stepSpec, inferInstance⟩)
  exact congrFun (congrFun (congrFun h tid) E) pc

/-- Löb induction for `wpRef` (supports arbitrary diverging and reactive loops). -/
theorem wpRef_loeb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIPropFor Extra}
    (h : iprop(▷ (∀ pc, P pc -∗ wpRef prog obs stepSpec tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ wpRef prog obs stepSpec tid E pc)) :
    ∀ pc, P pc ⊢ wpRef prog obs stepSpec tid E pc := by
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(∀ pc, P pc -∗ wpRef prog obs stepSpec tid E pc) :=
    mtU_loeb h
  intro pc
  exact Iris.BI.emp_sep.mpr.trans
    ((Iris.BI.sep_mono (hall.trans (Iris.BI.forall_elim pc)) .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpOneStepRef_mono {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post1 Post2 : ThreadNextU → MtIPropFor Extra}
    (hPost : ∀ tn, Post1 tn ⊢ Post2 tn) :
    wpOneStepRef prog obs stepSpec childWp tid E pc Post1 ⊢
      wpOneStepRef prog obs stepSpec childWp tid E pc Post2 := by
  unfold wpOneStepRef
  refine Iris.BI.forall_intro fun msB => (Iris.BI.forall_elim msB).trans ?_
  refine Iris.BI.forall_intro fun msA => (Iris.BI.forall_elim msA).trans ?_
  refine Iris.BI.forall_intro fun k => (Iris.BI.forall_elim k).trans ?_
  refine Iris.BI.forall_intro fun tr => (Iris.BI.forall_elim tr).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (fupd_mono (Iris.BI.sep_mono .rfl ?_))
  refine Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans ?_
  refine Iris.BI.forall_intro fun msB'_raw => (Iris.BI.forall_elim msB'_raw).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (Iris.BI.later_mono (Iris.BI.wand_mono .rfl (fupd_mono ?_)))
  refine Iris.BI.exists_elim fun msB' => Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro msB')
  exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (hPost _) .rfl)))

theorem wpOneStepRef_frame_r {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} {R : MtIPropFor Extra} :
    iprop(wpOneStepRef prog obs stepSpec childWp tid E pc Post ∗ R) ⊢
      wpOneStepRef prog obs stepSpec childWp tid E pc (fun tn => iprop(Post tn ∗ R)) := by
  conv => rhs; unfold wpOneStepRef
  refine Iris.BI.forall_intro fun msB => Iris.BI.forall_intro fun msA =>
    Iris.BI.forall_intro fun k => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hre :
      iprop(((wpOneStepRef prog obs stepSpec childWp tid E pc Post ∗ R) ∗
            MtRefStateInterpAt prog obs msB msA k tr) ∗
            ⌜∀ ts, msB.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝) ⊢
      iprop((|={E, ∅}=> (
              ⌜ThreadCanStepOrDoneU prog msB tid⌝ ∗
              ∀ (os : Tid) (msB'_raw : MtState), ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝ -∗
                ▷ (£ 1 -∗
                  |={∅, E}=> (
                    ∃ msB' : GhostMtState,
                      ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                      ⌜MtStepsPlus prog msA (stepSpec msB.ms os msB'_raw msA k).1 ∨
                        ((stepSpec msB.ms os msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os msB'_raw msA k).2 < k)⌝ ∗
                      MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os msB'_raw msA k).1
                        (stepSpec msB.ms os msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                      Post (threadNextU msB' tid) ∗
                      wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                      (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp msB' msB.nextTid ⊤
                       else iprop(emp)))))) ∗ R) := by
    have hpull : ∀ A B C D : MtIPropFor Extra, iprop(((A ∗ B) ∗ C) ∗ D) ⊢ iprop(((A ∗ C) ∗ D) ∗ B) :=
      fun A B C D =>
        (Iris.BI.sep_mono (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)) .rfl).trans
          (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr))
    refine (hpull _ _ _ _).trans (Iris.BI.sep_mono ?_ .rfl)
    unfold wpOneStepRef
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono
      ((Iris.BI.forall_elim msB).trans ((Iris.BI.forall_elim msA).trans
        ((Iris.BI.forall_elim k).trans (Iris.BI.forall_elim tr)))) .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine hre.trans (fupd_frame_r.trans (fupd_mono ?_))
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_
  apply Iris.BI.wand_intro
  have h1 :
      iprop(((∀ (os0 : Tid) (msB'' : MtState), ⌜liveOsTid msB tid = some os0 ∧ MtStep prog msB.ms os0 msB''⌝ -∗
              ▷ (£ 1 -∗ |={∅, E}=> (
                ∃ msB' : GhostMtState,
                  ⌜msB'.ms = msB'' ∧ GhostMtStepRel msB msB' tid⌝ ∗
                  ⌜MtStepsPlus prog msA (stepSpec msB.ms os0 msB'' msA k).1 ∨
                    ((stepSpec msB.ms os0 msB'' msA k).1 = msA ∧ (stepSpec msB.ms os0 msB'' msA k).2 < k)⌝ ∗
                  MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os0 msB'' msA k).1
                    (stepSpec msB.ms os0 msB'' msA k).2 (tr ++ mtStepEffects prog msB.ms os0 msB'') ∗
                  Post (threadNextU msB' tid) ∗
                  wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                  (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp msB' msB.nextTid ⊤
                   else iprop(emp))))) ∗ R) ∗ ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝) ⊢
      iprop((▷ (£ 1 -∗ |={∅, E}=> (
              ∃ msB' : GhostMtState,
                ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                ⌜MtStepsPlus prog msA (stepSpec msB.ms os msB'_raw msA k).1 ∨
                  ((stepSpec msB.ms os msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os msB'_raw msA k).2 < k)⌝ ∗
                MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os msB'_raw msA k).1
                  (stepSpec msB.ms os msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                Post (threadNextU msB' tid) ∗
                wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp msB' msB.nextTid ⊤
                 else iprop(emp))))) ∗ ▷ R) := by
    refine (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)).trans ?_
    refine Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim os).trans (Iris.BI.forall_elim msB'_raw)) .rfl).trans (Iris.BI.wand_elim .rfl))
      Iris.BI.later_intro
  refine h1.trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_))
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  have hex_pull : ∀ (Φ : GhostMtState → MtIPropFor Extra),
      iprop((∃ x, Φ x) ∗ R) ⊢ iprop(∃ x, Φ x ∗ R) := fun Φ =>
    (Iris.BI.sep_mono (Iris.BI.exists_elim fun x => Iris.BI.wand_intro
      (Iris.BI.exists_intro (Ψ := fun x => iprop(Φ x ∗ R)) x)) .rfl).trans (Iris.BI.wand_elim .rfl)
  refine (hex_pull _).trans (Iris.BI.exists_elim fun msB' => Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro msB'))
  have hshuf : ∀ A0 A B C D E' : MtIPropFor Extra,
      iprop((A0 ∗ A ∗ B ∗ C ∗ D) ∗ E') ⊢ iprop(A0 ∗ A ∗ B ∗ (C ∗ E') ∗ D) := fun A0 A B C D E' => by
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
  exact hshuf _ _ _ _ _ _

theorem wpOneStepRef_fupd_open {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp : WpCarrier Extra}
    {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|={E1, E2}=> wpOneStepRef prog obs stepSpec childWp tid E2 pc
        (fun tn => iprop(|={E2, E1}=> Post tn))) ⊢
      wpOneStepRef prog obs stepSpec childWp tid E1 pc Post := by
  unfold wpOneStepRef
  refine Iris.BI.forall_intro fun msB => Iris.BI.forall_intro fun msA =>
    Iris.BI.forall_intro fun k => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono fupd_frame_r .rfl).trans fupd_frame_r).trans ((fupd_mono ?_).trans fupd_trans)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono
    ((Iris.BI.forall_elim msB).trans ((Iris.BI.forall_elim msA).trans
      ((Iris.BI.forall_elim k).trans (Iris.BI.forall_elim tr)))) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ((Iris.BI.wand_elim .rfl).trans (fupd_mono ?_))
  refine Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans
    (Iris.BI.forall_intro fun msB'_raw => (Iris.BI.forall_elim msB'_raw).trans ?_))
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (Iris.BI.later_mono (Iris.BI.wand_mono .rfl ?_))
  refine (fupd_mono ?_).trans fupd_trans
  refine Iris.BI.exists_elim fun msB' => ?_
  have hpull : ∀ A0 A B C D : MtIPropFor Extra,
      iprop(A0 ∗ A ∗ B ∗ (|={E2, E1}=> C) ∗ D) ⊢ iprop(|={E2, E1}=> (A0 ∗ A ∗ B ∗ C ∗ D)) := fun A0 A B C D => by
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl fupd_frame_r))).trans ?_
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl fupd_frame_l)).trans
      ((Iris.BI.sep_mono .rfl fupd_frame_l).trans fupd_frame_l)
  refine (hpull _ _ _ (Post (threadNextU msB' tid)) _).trans (fupd_mono ?_)
  exact Iris.BI.exists_intro (Ψ := fun msB' : GhostMtState => iprop(
    ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
    ⌜MtStepsPlus prog msA (stepSpec msB.ms os msB'_raw msA k).1 ∨
      ((stepSpec msB.ms os msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os msB'_raw msA k).2 < k)⌝ ∗
    MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os msB'_raw msA k).1
      (stepSpec msB.ms os msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
    Post (threadNextU msB' tid) ∗
    wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
    (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp msB' msB.nextTid ⊤
     else iprop(emp)))) msB'

/-- Fancy-update absorption into `wpRef`. -/
theorem wpRef_fupd {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|={E, E}=> wpRef (Extra := Extra) prog obs stepSpec tid E pc) ⊢
      wpRef prog obs stepSpec tid E pc := by
  conv => rhs; rw [wpRef_unfold]
  unfold wpRefPre
  refine (fupd_mono ?_).trans wpOneStepRef_fupd_open
  conv => lhs; rw [wpRef_unfold]
  exact wpOneStepRef_mono fun _ => fupd_intro

/-- Basic-update absorption into `wpRef`. -/
theorem bupd_wpRef {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|==> wpRef (Extra := Extra) prog obs stepSpec tid E pc) ⊢
      wpRef prog obs stepSpec tid E pc :=
  bupd_fupd.trans wpRef_fupd

/-- Open a timeless Iris invariant `inv N I` (`N ⊆ E`) around one `wpOneStepRef` step. -/
theorem wpOneStepRef_inv_timeless {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Iris.BI.Timeless I] {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepRef prog obs stepSpec childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepRef prog obs stepSpec childWp tid E pc Post := by
  refine ((Iris.BI.sep_mono (inv_acc_timeless N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepRef_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N, E}=> emp)) ∗
            (I -∗ wpOneStepRef prog obs stepSpec childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
        iprop(wpOneStepRef prog obs stepSpec childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)) ∗
              (I -∗ |={E \ N, E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepRef_frame_r.trans (wpOneStepRef_mono fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N, E}=> emp)) ⊢
        iprop((|={E \ N, E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open a timeless Iris invariant `inv N I` (`N ⊆ E`) around one step of `wpRef`. -/
theorem wpRef_inv_timeless {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Iris.BI.Timeless I]
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepRef prog obs stepSpec (wpRef prog obs stepSpec) tid (E \ N) pc
        (fun tn => iprop(I ∗ threadContRefOf prog obs stepSpec (wpRef prog obs stepSpec) tid E tn)))) ⊢
      wpRef prog obs stepSpec tid E pc := by
  conv => rhs; rw [wpRef_unfold]
  exact wpOneStepRef_inv_timeless hsub

/-- Open an arbitrary (possibly non-timeless) impredicative Iris invariant `inv N I` (`N ⊆ E`)
    by spending one later credit `£ 1` via `inv_acc_lc`. -/
theorem wpOneStepRef_inv_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepRef prog obs stepSpec childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepRef prog obs stepSpec childWp tid E pc Post := by
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine ((Iris.BI.sep_mono (inv_acc_lc N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepRef_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N, E}=> emp)) ∗
            (I -∗ wpOneStepRef prog obs stepSpec childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
        iprop(wpOneStepRef prog obs stepSpec childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)) ∗
              (I -∗ |={E \ N, E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepRef_frame_r.trans (wpOneStepRef_mono fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N, E}=> emp)) ⊢
        iprop((|={E \ N, E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open an arbitrary impredicative Iris invariant `inv N I` (`N ⊆ E`) around one step of `wpRef`
    using one later credit `£ 1`. -/
theorem wpRef_inv_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepRef prog obs stepSpec (wpRef prog obs stepSpec) tid (E \ N) pc
        (fun tn => iprop(I ∗ threadContRefOf prog obs stepSpec (wpRef prog obs stepSpec) tid E tn)))) ⊢
      wpRef prog obs stepSpec tid E pc := by
  conv => rhs; rw [wpRef_unfold]
  exact wpOneStepRef_inv_lc hsub

private theorem threadContU_tot_to_ref_mono {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {W1 W2 : WpCarrier Extra}
    (hW : ∀ t e p, W1 t e p ⊢ W2 t e p) (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadContU .tot W1 ms' tid E ⊢ threadContRef prog obs stepSpec W2 ms' tid E := by
  rw [threadContU_eq]
  unfold threadContRef
  cases threadNextU ms' tid with
  | done => rw [threadContOf_done]; exact .rfl
  | runnable pc' => rw [threadContOf_runnable]; exact hW tid E pc'
  | blocked pc' rb' => rw [threadContOf_blocked_tot]; exact Iris.BI.pure_elim' False.elim

private theorem mtStep_not_of_groupExitR {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {st : ExecStatus} (hge : ms.shared.groupExit = some st) (hstep : MtStep prog ms tid ms') :
    False := by
  cases hstep with
  | exec h _ _ _ _ _ _ => rw [hge] at h; cases h
  | exec_svc h _ _ _ _ _ _ => rw [hge] at h; cases h
  | exec_svc_movprfx h _ _ _ _ _ => rw [hge] at h; cases h
  | halt_unmapped h _ _ _ _ _ => rw [hge] at h; cases h
  | deliver_sig _ h _ _ _ _ _ _ => rw [hge] at h; cases h
  | exec_rt_sigreturn_trampoline _ h _ _ _ _ _ _ => rw [hge] at h; cases h
  | futex_signal_wake _ h _ _ _ _ _ => rw [hge] at h; cases h
  | futex_spurious_wake h _ _ _ _ _ => rw [hge] at h; cases h
  | futex_deadlock_stutter h _ _ _ _ _ => rw [hge] at h; cases h

private theorem fupd_empty_mask_introR {Extra : Nat → Iris.GFunctor} {E : CoPset}
    {P : MtIPropFor Extra} : P ⊢ iprop(|={E, ∅}=> P) :=
  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
    (fupd_mask_subseteq (E1 := E) (E2 := ∅) (fun _ h => False.elim (CoPset.mem_empty h))) .rfl)).trans
    (fupd_frame_r.trans (fupd_mono Iris.BI.sep_elim_right))

private theorem assert_pure_ref {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} {φ : Prop}
    (h : P ⊢ (⌜φ⌝ : MtIPropFor Extra)) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.and_intro h .rfl).trans
    (Iris.BI.pure_elim_left fun hφ => mtU_sep_pure_intro_l hφ .rfl)

/-- General lifting lemma from any total-mode `wpOneStepModeStop .tot` rule in `MtWpUnified`
    into `wpOneStepRef`, updating `ownSpecStateFrag msA k ==∗ ownSpecStateFrag msA' k'`. -/
theorem wpOneStepRef_lift {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp1 childWp2 : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {msA msA' : MtState} {k k' : Nat}
    {stopPost : MtState → Prop}
    {InvB : GhostMtState → Prop}
    {P : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstop_not_run : ∀ ms : MtState, ms.shared.groupExit = none → ¬ stopPost ms)
    (hInvB : ∀ msB : GhostMtState, iprop(P ∗ ownMtStateAuth msB) ⊢ (⌜InvB msB⌝ : MtIPropFor Extra))
    (hstep : P ⊢ wpOneStepModeStop .tot prog (fun ms _ => stopPost ms) childWp1 tid E pc Post)
    (hadv : MtStepsPlus prog msA msA' ∨ (msA' = msA ∧ k' < k))
    (hsim : ∀ (msB : GhostMtState) (os : Tid) (msB'_raw : MtState) (msB' : GhostMtState),
      MtStateWfU msB →
      msB.shared.groupExit = none →
      (∀ ts, msB.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none) →
      InvB msB →
      obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace →
      liveOsTid msB tid = some os →
      MtStep prog msB.ms os msB'_raw →
      msB'.ms = msB'_raw →
      GhostMtStepRel msB msB' tid →
      stepSpec msB.ms os msB'_raw msA k = (msA', k') ∧
      obs.projectTrace msB'_raw.toLinuxOsState.trace = obs.projectTrace msA'.toLinuxOsState.trace ∧
      (stopPost msB'_raw → RefStopSim prog obs msB'_raw msA') ∧
      RefDeadlockSim prog msB'_raw msA' ∧
      (msB'.nextTid > msB.nextTid → ∀ t e p, childWp1 t e p ⊢ childWp2 t e p)) :
    iprop(P ∗ ownSpecStateFrag msA k) ⊢
      wpOneStepRef prog obs stepSpec childWp2 tid E pc
        (fun tn => iprop(Post tn ∗ ownSpecStateFrag msA' k')) := by
  unfold wpOneStepRef
  refine Iris.BI.forall_intro fun msB => Iris.BI.forall_intro fun msA0 =>
    Iris.BI.forall_intro fun k0 => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hguard => ?_)
  cases hge : msB.shared.groupExit with
  | some st =>
    refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introR
    refine mtU_sep_pure_intro_l (by rw [threadCanStepOrDoneU_eq]; exact Or.inl (by simp [hge])) ?_
    refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_
    apply Iris.BI.wand_intro
    exact Iris.BI.sep_comm.mp.trans
      (mtU_sep_pure_elim_l fun ⟨_, hmt⟩ => False.elim (mtStep_not_of_groupExitR hge hmt))
  | none =>
    have hfacts :
        iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜(msA0 = msA ∧ k0 = k) ∧ MtStateWfU msB ∧ InvB msB ∧
           obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA0.toLinuxOsState.trace⌝ := by
      have hag : iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜msA0 = msA ∧ k0 = k⌝ := by
        unfold MtRefStateInterpAt
        refine (Iris.BI.sep_mono Iris.BI.sep_elim_right
          (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans ?_
        exact Iris.BI.sep_comm.mp.trans (ownSpecState_agree msA0 msA k0 k)
      have hwfE : iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜MtStateWfU msB⌝ := by
        unfold MtRefStateInterpAt
        rw [mtStateInterpStop_eq]
        exact Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))))
      have hinvE : iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜InvB msB⌝ := by
        unfold MtRefStateInterpAt
        rw [mtStateInterpStop_eq]
        exact (Iris.BI.sep_mono Iris.BI.sep_elim_left
          (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)).trans (hInvB msB)
      have htrE : iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA0.toLinuxOsState.trace⌝ := by
        unfold MtRefStateInterpAt
        exact Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))
      have hcomb1 : iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜InvB msB ∧ obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA0.toLinuxOsState.trace⌝ :=
        (Iris.BI.and_intro hinvE htrE).trans Iris.BI.pure_and.mp
      have hcomb2 : iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA0 k0 tr) ⊢
          ⌜MtStateWfU msB ∧ InvB msB ∧ obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA0.toLinuxOsState.trace⌝ :=
        (Iris.BI.and_intro hwfE hcomb1).trans Iris.BI.pure_and.mp
      exact (Iris.BI.and_intro hag hcomb2).trans Iris.BI.pure_and.mp
    refine (assert_pure_ref hfacts).trans (mtU_sep_pure_elim_l fun ⟨⟨hmsA_eq, hk_eq⟩, hwf, hinv, htr⟩ => ?_)
    subst msA0; subst k0
    have hsi_swap :
        MtStateInterpStop (Extra := Extra) prog (fun m _ => RefStopSim prog obs m msA) msB tr ⊢
          MtStateInterpStop prog (fun ms _ => stopPost ms) msB tr := by
      rw [mtStateInterpStop_eq, mtStateInterpStop_eq]
      exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
          (Iris.BI.pure_mono fun _ => Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge])) .rfl))))
    have hsplit :
        iprop((P ∗ ownSpecStateFrag msA k) ∗ MtRefStateInterpAt prog obs msB msA k tr) ⊢
          iprop((P ∗ MtStateInterpStop prog (fun ms _ => stopPost ms) msB tr) ∗
                (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k)) := by
      unfold MtRefStateInterpAt
      have hdrop :
          iprop(MtStateInterpStop (Extra := Extra) prog (fun m _ => RefStopSim prog obs m msA) msB tr ∗
                ownSpecStateAuth msA k ∗
                ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
                ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢
            iprop(MtStateInterpStop prog (fun ms _ => stopPost ms) msB tr ∗ ownSpecStateAuth msA k) :=
        Iris.BI.sep_mono hsi_swap Iris.BI.sep_elim_left
      refine (Iris.BI.sep_mono .rfl hdrop).trans ?_
      calc iprop((P ∗ ownSpecStateFrag msA k) ∗ (MtStateInterpStop _ _ _ _ ∗ ownSpecStateAuth msA k))
          ⊢ iprop(P ∗ (ownSpecStateFrag msA k ∗ (MtStateInterpStop _ _ _ _ ∗ ownSpecStateAuth msA k))) :=
            Iris.BI.sep_assoc.mp
        _ ⊢ iprop(P ∗ (MtStateInterpStop _ _ _ _ ∗ (ownSpecStateFrag msA k ∗ ownSpecStateAuth msA k))) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
              ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
        _ ⊢ iprop((P ∗ MtStateInterpStop _ _ _ _) ∗ (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k)) :=
            Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
    have hcall :
        iprop(P ∗ MtStateInterpStop prog (fun ms _ => stopPost ms) msB tr) ⊢
          iprop(|={E, ∅}=> (
            ⌜stopPost msB.ms⌝ ∨
            (⌜ThreadCanStepOrDoneU prog msB tid⌝ ∗
             ∀ (os : Tid) (msB'_raw : MtState), ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝ -∗
               |={∅, E}=> (
                 ∃ msB' : GhostMtState,
                   ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                   MtStateInterpStop prog (fun ms _ => stopPost ms) msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                   Post (threadNextU msB' tid) ∗
                   wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                   (if msB'.nextTid > msB.nextTid then threadContU .tot childWp1 msB' msB.nextTid ⊤
                    else iprop(emp)))))) := by
      refine (Iris.BI.sep_mono hstep .rfl).trans ?_
      rw [wpOneStepModeStop_eq]
      refine (Iris.BI.sep_mono ((Iris.BI.forall_elim msB).trans (Iris.BI.forall_elim tr)) .rfl).trans ?_
      refine (Iris.BI.wand_elim .rfl).trans ?_
      exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans
        ((Iris.BI.wand_elim .rfl).trans (fupd_mono (Iris.BI.or_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans
            (Iris.BI.forall_intro fun msB'_raw => (Iris.BI.forall_elim msB'_raw).trans
              (Iris.BI.wand_mono .rfl (by
                simp only [laterMode_tot, lcMode_tot]
                exact Iris.BI.sep_emp.mpr.trans (Iris.BI.wand_elim .rfl)))))))))
    refine hsplit.trans ((Iris.BI.sep_mono hcall .rfl).trans (fupd_frame_r.trans (fupd_mono ?_)))
    have hor :
        iprop((⌜stopPost msB.ms⌝ ∨
              (⌜ThreadCanStepOrDoneU prog msB tid⌝ ∗
               ∀ (os : Tid) (msB'_raw : MtState), ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝ -∗
                 |={∅, E}=> (
                   ∃ msB' : GhostMtState,
                     ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                     MtStateInterpStop prog (fun ms _ => stopPost ms) msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                     Post (threadNextU msB' tid) ∗
                     wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                     (if msB'.nextTid > msB.nextTid then threadContU .tot childWp1 msB' msB.nextTid ⊤
                      else iprop(emp))))) ∗
              (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k)) ⊢
        iprop(⌜ThreadCanStepOrDoneU prog msB tid⌝ ∗
              ((∀ (os : Tid) (msB'_raw : MtState), ⌜liveOsTid msB tid = some os ∧ MtStep prog msB.ms os msB'_raw⌝ -∗
                 |={∅, E}=> (
                   ∃ msB' : GhostMtState,
                     ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                     MtStateInterpStop prog (fun ms _ => stopPost ms) msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                     Post (threadNextU msB' tid) ∗
                     wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                     (if msB'.nextTid > msB.nextTid then threadContU .tot childWp1 msB' msB.nextTid ⊤
                      else iprop(emp)))) ∗
               (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k))) := by
      refine (Iris.BI.sep_mono (Iris.BI.or_elim
        (Iris.BI.pure_elim' fun hs => False.elim (hstop_not_run msB.ms hge hs)) .rfl) .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp
    refine hor.trans (Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_))
    apply Iris.BI.wand_intro
    refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨hos, hmt⟩ => ?_)
    refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
    apply Iris.BI.wand_intro
    refine Iris.BI.sep_elim_left.trans ?_
    refine (Iris.BI.sep_mono
      (((Iris.BI.forall_elim (PROP := MtIPropFor Extra) os).trans (Iris.BI.forall_elim msB'_raw)).trans
        ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hos, hmt⟩))).trans (Iris.BI.wand_elim .rfl)))
      ((ownSpecState_update msA msA msA' k k k').trans (bupd_fupd (E := E)))).trans ?_
    refine ((fupd_frame_r (E1 := ∅) (E2 := E)).trans (fupd_mono (fupd_frame_l (E1 := E) (E2 := E)))).trans
      (fupd_trans.trans (fupd_mono ?_))
    have hex_pull : ∀ (Φ : GhostMtState → MtIPropFor Extra) (S : MtIPropFor Extra),
        iprop((∃ x, Φ x) ∗ S) ⊢ iprop(∃ x, Φ x ∗ S) := fun Φ S =>
      (Iris.BI.sep_mono (Iris.BI.exists_elim fun x => Iris.BI.wand_intro
        (Iris.BI.exists_intro (Ψ := fun x => iprop(Φ x ∗ S)) x)) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine (hex_pull _ _).trans (Iris.BI.exists_elim fun msB' => ?_)
    refine Iris.BI.sep_assoc.mp.trans (mtU_sep_pure_elim_l fun ⟨hms'_eq, hrel_step⟩ => ?_)
    obtain ⟨hss, htr', hstop', hdl', hchW⟩ := hsim msB os msB'_raw msB' hwf hge hguard hinv htr hos hmt hms'_eq hrel_step
    refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro msB')
    rw [hss]
    refine mtU_sep_pure_intro_l ⟨hms'_eq, hrel_step⟩ ?_
    refine mtU_sep_pure_intro_l hadv ?_
    have hsi_post :
        MtStateInterpStop (Extra := Extra) prog (fun ms _ => stopPost ms) msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) ⊢
          MtStateInterpStop prog (fun m _ => RefStopSim prog obs m msA') msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) := by
      rw [mtStateInterpStop_eq, mtStateInterpStop_eq]
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun h => ?_) .rfl))))
      rcases h with hrun | hst
      · exact Or.inl hrun
      · rw [hms'_eq] at hst ⊢; exact Or.inr (hstop' hst)
    have hchild :
        (if msB'.nextTid > msB.nextTid then threadContU (Extra := Extra) .tot childWp1 msB' msB.nextTid ⊤ else iprop(emp)) ⊢
        (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp2 msB' msB.nextTid ⊤ else iprop(emp)) := by
      split
      · next hgt => exact threadContU_tot_to_ref_mono (hchW hgt) msB' msB.nextTid ⊤
      · exact .rfl
    have hre :
        iprop((MtStateInterpStop prog (fun ms _ => stopPost ms) msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
               Post (threadNextU msB' tid) ∗
               wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
               (if msB'.nextTid > msB.nextTid then threadContU .tot childWp1 msB' msB.nextTid ⊤ else iprop(emp))) ∗
              (ownSpecStateAuth msA' k' ∗ ownSpecStateFrag msA' k')) ⊢
        iprop((MtStateInterpStop prog (fun m _ => RefStopSim prog obs m msA') msB' (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
               ownSpecStateAuth msA' k') ∗
              (Post (threadNextU msB' tid) ∗ ownSpecStateFrag msA' k') ∗
              wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
              (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec childWp2 msB' msB.nextTid ⊤ else iprop(emp))) := by
      have hre0 : ∀ A B C D X Y : MtIPropFor Extra,
          iprop((A ∗ B ∗ C ∗ D) ∗ (X ∗ Y)) ⊢ iprop((A ∗ X) ∗ (B ∗ Y) ∗ C ∗ D) := fun A B C D X Y => by
        calc iprop((A ∗ B ∗ C ∗ D) ∗ (X ∗ Y))
            ⊢ iprop(A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ Y))) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop(A ∗ (X ∗ ((B ∗ (C ∗ D)) ∗ Y))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans
                (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))
          _ ⊢ iprop((A ∗ X) ∗ ((B ∗ (C ∗ D)) ∗ Y)) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((A ∗ X) ∗ ((B ∗ Y) ∗ (C ∗ D))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
                ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr))
      refine (hre0 _ _ _ _ _ _).trans ?_
      exact Iris.BI.sep_mono (Iris.BI.sep_mono hsi_post .rfl)
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hchild))
    refine hre.trans (Iris.BI.sep_mono ?_ .rfl)
    unfold MtRefStateInterpAt
    have htr'_g : obs.projectTrace msB'.toLinuxOsState.trace = obs.projectTrace msA'.toLinuxOsState.trace := by
      change obs.projectTrace msB'.ms.toLinuxOsState.trace = _
      rw [hms'_eq]; exact htr'
    have hdl'_g : RefDeadlockSim prog msB'.ms msA' := by rw [hms'_eq]; exact hdl'
    exact Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans
      (Iris.BI.sep_mono .rfl (mtU_sep_pure_intro_l htr'_g (Iris.BI.pure_intro hdl'_g))))

/-- Lockstep refinement rule (`wpRef_step_lockstep`): advances the implementation by 1 step via a
    `wpOneStepModeStop .tot` rule while advancing the specification by 1+ steps
    (`MtStepsPlus prog msA msA'`), resetting the stutter budget arbitrarily to `k'`. -/
theorem wpRef_step_lockstep {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp1 : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {msA msA' : MtState} {k k' : Nat}
    {stopPost : MtState → Prop} {InvB : GhostMtState → Prop}
    {P : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstop_not_run : ∀ ms : MtState, ms.shared.groupExit = none → ¬ stopPost ms)
    (hInvB : ∀ msB : GhostMtState, iprop(P ∗ ownMtStateAuth msB) ⊢ (⌜InvB msB⌝ : MtIPropFor Extra))
    (hstep : P ⊢ wpOneStepModeStop .tot prog (fun ms _ => stopPost ms) childWp1 tid E pc Post)
    (hspec : MtStepsPlus prog msA msA')
    (hsim : ∀ (msB : GhostMtState) (os : Tid) (msB'_raw : MtState) (msB' : GhostMtState),
      MtStateWfU msB →
      msB.shared.groupExit = none →
      (∀ ts, msB.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none) →
      InvB msB →
      obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace →
      liveOsTid msB tid = some os →
      MtStep prog msB.ms os msB'_raw →
      msB'.ms = msB'_raw →
      GhostMtStepRel msB msB' tid →
      stepSpec msB.ms os msB'_raw msA k = (msA', k') ∧
      obs.projectTrace msB'_raw.toLinuxOsState.trace = obs.projectTrace msA'.toLinuxOsState.trace ∧
      (stopPost msB'_raw → RefStopSim prog obs msB'_raw msA') ∧
      RefDeadlockSim prog msB'_raw msA' ∧
      (msB'.nextTid > msB.nextTid → ∀ t e p, childWp1 t e p ⊢ wpRef prog obs stepSpec t e p))
    (hcont : ∀ tn, iprop(Post tn ∗ ownSpecStateFrag msA' k') ⊢
      threadContRefOf prog obs stepSpec (wpRef prog obs stepSpec) tid E tn) :
    iprop(P ∗ ownSpecStateFrag msA k) ⊢ wpRef prog obs stepSpec tid E pc := by
  conv => rhs; rw [wpRef_unfold]
  exact (wpOneStepRef_lift hstop_not_run hInvB hstep (Or.inl hspec) hsim).trans
    (wpOneStepRef_mono hcont)

/-- Stutter refinement rule (`wpRef_step_stutter`): advances the implementation by 1 step while
    keeping `msA` unchanged and strictly decreasing the stutter budget (`k + 1 → k`). -/
theorem wpRef_step_stutter {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {childWp1 : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {msA : MtState} {k : Nat}
    {stopPost : MtState → Prop} {InvB : GhostMtState → Prop}
    {P : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstop_not_run : ∀ ms : MtState, ms.shared.groupExit = none → ¬ stopPost ms)
    (hInvB : ∀ msB : GhostMtState, iprop(P ∗ ownMtStateAuth msB) ⊢ (⌜InvB msB⌝ : MtIPropFor Extra))
    (hstep : P ⊢ wpOneStepModeStop .tot prog (fun ms _ => stopPost ms) childWp1 tid E pc Post)
    (hsim : ∀ (msB : GhostMtState) (os : Tid) (msB'_raw : MtState) (msB' : GhostMtState),
      MtStateWfU msB →
      msB.shared.groupExit = none →
      (∀ ts, msB.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none) →
      InvB msB →
      obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace →
      liveOsTid msB tid = some os →
      MtStep prog msB.ms os msB'_raw →
      msB'.ms = msB'_raw →
      GhostMtStepRel msB msB' tid →
      stepSpec msB.ms os msB'_raw msA (k + 1) = (msA, k) ∧
      obs.projectTrace msB'_raw.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace ∧
      (stopPost msB'_raw → RefStopSim prog obs msB'_raw msA) ∧
      RefDeadlockSim prog msB'_raw msA ∧
      (msB'.nextTid > msB.nextTid → ∀ t e p, childWp1 t e p ⊢ wpRef prog obs stepSpec t e p))
    (hcont : ∀ tn, iprop(Post tn ∗ ownSpecStateFrag msA k) ⊢
      threadContRefOf prog obs stepSpec (wpRef prog obs stepSpec) tid E tn) :
    iprop(P ∗ ownSpecStateFrag msA (k + 1)) ⊢ wpRef prog obs stepSpec tid E pc := by
  conv => rhs; rw [wpRef_unfold]
  exact (wpOneStepRef_lift hstop_not_run hInvB hstep (Or.inr ⟨rfl, Nat.lt_succ_self k⟩) hsim).trans
    (wpOneStepRef_mono hcont)

private theorem execThreadPure_nonExclStoreR {ms : MtState} {tid : Tid} {ts : ThreadState}
    {inst : Instr} (_hnst : isExclStoreInstrU inst = false) :
    ∃ (newMon : Option ExclMonitor) (invOthers : Bool),
      execThreadPure ms tid ts inst =
        ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts)) newMon invOthers :=
  ⟨_, _, rfl⟩

private theorem fetchMem_of_mtRelR {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {f : MtMachineFrag}
    (hts : ms.threads tid = some ts) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f)) :
    prog.fetchMem ms.shared.mem pc = some inst := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_op, projectTid_atTid] at hs
  have ⟨hcan, hread⟩ := canExec_and_read32_of_fragCodeAt_word_core arm64LinuxCpuView hs
  change ms.shared.mem.canExec pc 4 = true at hcan
  change ms.shared.mem.read32 pc = word at hread
  unfold CpuProgram.fetchMem
  have hne : ¬ (pc.toNat % 4 ≠ 0) := fun h => h halign
  simp [hne, hcan, hread, hdec]

private theorem fetchState_of_mtRelR {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {f : MtMachineFrag}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f)) :
    prog.fetchState (ms.toThreadSingle ts) = some inst := by
  have hfmem := fetchMem_of_mtRelR (prog := prog) hts halign hdec hrel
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
  change prog.fetchMem ms.shared.mem ts.pc = some inst
  rw [hpc]; exact hfmem

private theorem mtMachineRelProp_mono_rightR {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelProp ms (a • b)) : MtMachineRelProp ms b :=
  mtMachineRelProp_mono_left (ORA.comm (x := a) (y := b) ▸ h)

private theorem wpOneStepRef_intro_running {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P : MtIPropFor Extra}
    (hstep : ∀ (msB : GhostMtState) (msA : MtState) (k : Nat) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect),
      MtStateWfU msB →
      msB.shared.groupExit = none →
      msB.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace →
      iprop(P ∗ ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            ownSpecStateAuth msA k) ⊢
        iprop(⌜∃ msB'_raw, MtStep prog msB.ms os msB'_raw⌝ ∗
              ∀ msB'_raw : MtState, ⌜MtStep prog msB.ms os msB'_raw⌝ -∗
                |==> (
                  ∃ msB' : GhostMtState,
                    ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                    ⌜MtStepsPlus prog msA (stepSpec msB.ms os msB'_raw msA k).1 ∨
                      ((stepSpec msB.ms os msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os msB'_raw msA k).2 < k)⌝ ∗
                    MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os msB'_raw msA k).1
                      (stepSpec msB.ms os msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                    threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid E ∗
                    wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                    (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                     else iprop(emp))))) :
    P ⊢ wpRef prog obs stepSpec tid E pc := by
  conv => rhs; rw [wpRef_unfold]
  unfold wpRefPre wpOneStepRef
  refine Iris.BI.forall_intro fun msB => Iris.BI.forall_intro fun msA =>
    Iris.BI.forall_intro fun k => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hguard => ?_)
  cases hge : msB.shared.groupExit with
  | some st =>
    refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introR
    refine mtU_sep_pure_intro_l (by rw [threadCanStepOrDoneU_eq]; exact Or.inl (by simp [hge])) ?_
    refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_
    apply Iris.BI.wand_intro
    exact Iris.BI.sep_comm.mp.trans
      (mtU_sep_pure_elim_l fun ⟨_, hmt⟩ => False.elim (mtStep_not_of_groupExitR hge hmt))
  | none =>
    cases hl : msB.lthreads tid with
    | none =>
      have hts : msB.threads tid = none := by simp [GhostMtState.threads, hl]
      refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introR
      refine mtU_sep_pure_intro_l (by rw [threadCanStepOrDoneU_eq]; exact Or.inr (Or.inl (by simp [hts]))) ?_
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨hos, _⟩ => False.elim ?_)
      rw [liveOsTid_none_of_threads_none hts] at hos; cases hos
    | some p =>
      rcases p with ⟨os0, ts⟩
      have hts : msB.threads tid = some ts := GhostMtState.threads_of_lthreads hl
      by_cases hrun : ts.status = .Running
      · have hos0 : liveOsTid msB tid = some os0 := liveOsTid_of_lthreads hl hrun
        have ⟨hpc_eq, haw⟩ := hguard ts hts hrun
        have hsi_elim :
            iprop(P ∗ MtRefStateInterpAt prog obs msB msA k tr) ⊢
            iprop(⌜MtStateWfU msB ∧
                   obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
                  (P ∗ ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                   (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                   (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
                   ownSpecStateAuth msA k)) := by
          unfold MtRefStateInterpAt
          rw [mtStateInterpStop_eq]
          simp only [hge, Option.isNone_none, ↓reduceIte]
          have hwfE :
              iprop(P ∗ (ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                    (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
                    ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
                    (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB)) ∗
                    ownSpecStateAuth msA k ∗
                    ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
                    ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢
                ⌜MtStateWfU msB ∧
                 obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ :=
            (Iris.BI.and_intro
              (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans
                (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
                  (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))))
              (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
                (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))).trans Iris.BI.pure_and.mp
          have hpack :
              iprop(P ∗ (ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                    (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
                    ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
                    (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB)) ∗
                    ownSpecStateAuth msA k ∗
                    ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
                    ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢
              iprop(P ∗ ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                    (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                    (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
                    ownSpecStateAuth msA k) := by
            refine Iris.BI.sep_mono .rfl ?_
            have hdrop :
                iprop((ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
                      ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
                      (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB)) ∗
                      ownSpecStateAuth msA k ∗
                      ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
                      ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢
                iprop((ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                      (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB)) ∗
                      ownSpecStateAuth msA k) :=
              Iris.BI.sep_mono
                (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                  (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right))))
                Iris.BI.sep_elim_left
            refine hdrop.trans ?_
            exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl
              (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)))
          exact (assert_pure_ref hwfE).trans (Iris.BI.sep_mono .rfl hpack)
        refine hsi_elim.trans (mtU_sep_pure_elim_l fun ⟨hwf, htr⟩ => ?_)
        refine (hstep msB msA k os0 ts tr hwf hge hl hrun hpc_eq haw htr).trans ?_
        have hp_can : (⌜∃ msB'_raw, MtStep prog msB.ms os0 msB'_raw⌝ : MtIPropFor Extra) ⊢
            ⌜ThreadCanStepOrDoneU prog msB tid⌝ :=
          Iris.BI.pure_mono fun ⟨msB'_raw, hst⟩ => by
            rw [threadCanStepOrDoneU_eq]; exact Or.inr (Or.inr ⟨os0, msB'_raw, hos0, hst⟩)
        refine (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
          (fupd_mask_subseteq (E1 := E) (E2 := ∅) (fun _ h => False.elim (CoPset.mem_empty h))) .rfl)).trans
          (fupd_frame_r.trans (fupd_mono ?_))
        refine Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono hp_can ?_))
        refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_
        apply Iris.BI.wand_intro
        refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨hos, hmt⟩ => ?_)
        rw [hos0, Option.some.injEq] at hos
        subst hos
        refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
        apply Iris.BI.wand_intro
        refine Iris.BI.sep_elim_left.trans ?_
        have hstep_bupd :
            iprop((∀ msB'_raw : MtState, ⌜MtStep prog msB.ms os0 msB'_raw⌝ ==∗
                ∃ msB' : GhostMtState,
                  ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                  ⌜MtStepsPlus prog msA (stepSpec msB.ms os0 msB'_raw msA k).1 ∨
                   ((stepSpec msB.ms os0 msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os0 msB'_raw msA k).2 < k)⌝ ∗
                  MtRefStateInterpAt (Extra := Extra) prog obs msB' (stepSpec msB.ms os0 msB'_raw msA k).1
                    (stepSpec msB.ms os0 msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os0 msB'_raw) ∗
                  threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid E ∗
                  wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                  (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                   else iprop(emp)))) ⊢
            |==> iprop(
              ∃ msB' : GhostMtState,
                ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                ⌜MtStepsPlus prog msA (stepSpec msB.ms os0 msB'_raw msA k).1 ∨
                 ((stepSpec msB.ms os0 msB'_raw msA k).1 = msA ∧ (stepSpec msB.ms os0 msB'_raw msA k).2 < k)⌝ ∗
                MtRefStateInterpAt prog obs msB' (stepSpec msB.ms os0 msB'_raw msA k).1
                  (stepSpec msB.ms os0 msB'_raw msA k).2 (tr ++ mtStepEffects prog msB.ms os0 msB'_raw) ∗
                threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid E ∗
                wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                 else iprop(emp))) :=
          (Iris.BI.forall_elim msB'_raw).trans
            ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hmt))).trans (Iris.BI.wand_elim .rfl))
        exact (Iris.BI.sep_mono (hstep_bupd.trans (bupd_fupd (E := ∅))) .rfl).trans
          ((fupd_frame_r.trans (fupd_mono (Iris.BI.sep_comm.mp.trans
            (fupd_frame_r.trans (fupd_mono (Iris.BI.sep_comm.mp.trans Iris.BI.sep_emp.mp)))))).trans fupd_trans)
      · have hrun_f : ts.isRunnable = false := by
          unfold ThreadState.isRunnable
          cases hst : ts.status with
          | Running => exact absurd hst hrun
          | _ => rfl
        refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introR
        refine mtU_sep_pure_intro_l (by rw [threadCanStepOrDoneU_eq]; exact Or.inr (Or.inl (by simp [hts, hrun_f]))) ?_
        refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun msB'_raw => ?_
        apply Iris.BI.wand_intro
        refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨hos, _⟩ => False.elim ?_)
        rw [liveOsTid_none_of_not_running hts hrun] at hos; cases hos

private theorem wpRef_step_pure_core {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr}
    {f f' : MtMachineFrag} {P_tc Q_tc : MtIPropFor Extra}
    {msA msA' : MtState} {k k' : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstrU inst = false)
    (hadv : MtStepsPlus prog msA msA' ∨ (msA' = msA ∧ k' < k))
    (htrA : obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace)
    (hstep_ok : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      let s' := execInstPure inst (ms.toThreadSingle ts)
      s'.status = .Running ∧
      s'.pc = pc' ∧
      s'.mem = ms.shared.mem ∧
      UserVaMapped s'.mem ∧
      s'.os = (ms.toThreadSingle ts).os ∧
      (∀ newMon invOthers (f_frame : MtMachineFrag),
        UserVaMapped ms.shared.mem →
        MtSigStateInv ms →
        MtMachineRelProp ms (f • f_frame) →
        MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame)) ∧
      (MtTpidrDiscardOnly f → MtTpidrDiscardOnly f') ∧
      (∀ newMon invOthers (f_frame : MtMachineFrag),
        MtDitRel ms (f • f_frame) →
        MtDitRel (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame)) ∧
      (∀ (tr : List Arm64.Effect) (rem : Nat),
        iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
          |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗ Q_tc)))
    (hspecFn : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      stepSpec ms.ms os (execThreadPure ms.ms os ts inst) msA k = (msA', k'))
    (hmon : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f')
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by first | assumption | decide)
    (hnm : isMovprfxInstrU inst = false := by first | assumption | decide)
    (hhw_upd : (∀ t, (f'.threads t).exclMonAddr = (f.threads t).exclMonAddr) ∧
      (∀ t, (f'.threads t).concExclMonAddr = (f.threads t).concExclMonAddr) ∧
      f'.zvaGranule = f.zvaGranule ∧ f'.cacheLine = f.cacheLine := by
      refine ⟨fun t => ?_, fun t => ?_, rfl, rfl⟩
      · simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
          apply_ite ThreadCpuFrag.exclMonAddr]
        rfl
      · simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
          apply_ite ThreadCpuFrag.concExclMonAddr]
        rfl)
    (hcpuf : f'.cpuBits = f.cpuBits := by rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag f ∗
          P_tc ∗
          ownSpecStateFrag msA k ∗
          (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗
            wpRef prog obs stepSpec tid E pc')) ⊢
      wpRef prog obs stepSpec tid E pc := by
  refine wpOneStepRef_intro_running fun msB msA0 k0 os ts tr hwf hge hl hrun hpc haw htr => ?_
  have hts : msB.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_raw : msB.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hos_getD : (msB.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag f ∗ P_tc ∗ ownSpecStateFrag msA k ∗
             (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) ∗
            ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            ownSpecStateAuth msA0 k0) ⊢
        ⌜(msA0 = msA ∧ k0 = k) ∧ UserVaMapped msB.shared.mem ∧ MtSigStateInv msB ∧
         MtMachineRelProp msB (atTid tid (fragCodeAt pc (leBytes32 word)) • f) ∧
         MtDitRel msB (atTid tid (fragCodeAt pc (leBytes32 word)) • f) ∧
         MtMovprfxInv msB ∧
         prog.fetchState (msB.toThreadSingle ts) = some inst⌝ := by
    refine (Iris.BI.and_intro ?_ ?_).trans Iris.BI.pure_and.mp
    · refine (Iris.BI.sep_mono
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)))).trans ?_
      exact Iris.BI.sep_comm.mp.trans (ownSpecState_agree msA0 msA k0 k)
    · have hdrop :
          iprop((ownMtFrag (Extra := Extra) (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                 ownMtFrag f ∗ P_tc ∗ ownSpecStateFrag msA k ∗
                 (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) ∗
                ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
                ownSpecStateAuth msA0 k0) ⊢
          iprop(ownMtStateAuth (Extra := Extra) msB ∗
            ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word)) • f)) := by
        rw [ownMtFrag_op]
        exact (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left) Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
      refine hdrop.trans ((Iris.BI.and_intro (ownMtStateAuth_frag_agree msB _)
        (Iris.BI.and_intro (ownMtStateAuth_frag_ditRel msB _)
          (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv msB)))).trans ?_)
      exact Iris.BI.pure_elim_left fun ⟨hva, hsig, hrel⟩ =>
        Iris.BI.pure_elim_left fun hdit => Iris.BI.pure_elim' fun hmov => Iris.BI.pure_intro
          ⟨hva, hsig, hrel, hdit, hmov, fetchState_of_mtRelR hts hpc halign hdec hrel⟩
  refine (assert_pure_ref hagree).trans
    (mtU_sep_pure_elim_l fun ⟨⟨hmsA_eq, hk_eq⟩, hva, hsig, hrel, hdit, hmov_inv, hfetch⟩ => ?_)
  subst msA0; subst k0
  have hinfo := hstep_ok msB os ts hl hrun hpc haw hva hsig hrel hdit
  rcases hinfo with ⟨hs'_run, hs'_pc, hs'_mem, hva', hos', hf_upd, hdisc, hdit_upd, htc⟩
  obtain ⟨newMon, invOthers, hnewMon, hexec_eq⟩ :=
    execThreadPure_nonExclU (ms := msB.ms) (tid := os) (ts := ts) hnot_stxr hnot_ldxr
  let s' := execInstPure inst (msB.toThreadSingle ts)
  let ms1 : GhostMtState := msB.applyThreadSingle tid ts s' newMon invOthers
  have hms1_ms : ms1.ms = execThreadPure msB.ms os ts inst := by
    rw [hexec_eq]
    change msB.ms.applyThreadSingle ((msB.osTid tid).getD tid) ts s' newMon invOthers = _
    rw [hos_getD]
  have hmov_ts : (msB.toThreadSingle ts).sve.pendingMovprfx = none := hmov_inv tid ts hts
  have hdet' : inst.isDetPure = true := by
    cases inst with
    | sve op => cases op <;> first | rfl | exact hdet
    | sysReg isRead sysreg rt =>
      cases isRead
      · by_cases hsr : sysreg = 0x5a20#15
        · subst hsr; simp [isDetPureInstrU] at hdet
        · simp [Arm64.Instr.isDetPure]
      · rfl
    | _ => rfl
  have hnm' : inst.isMovprfx = false := by
    cases inst with
    | sve op => cases op <;> first | rfl | exact hnm
    | _ => rfl
  have hexec_det : execInst inst (msB.toThreadSingle ts) = .det s' := execInst_eq_det hmov_ts hdet'
  have hstep1 : MtStep prog msB.ms os (execThreadPure msB.ms os ts inst) :=
    MtStep.exec hge hos_raw hrun haw hfetch hnot_svc (by rw [hexec_det]; rfl)
  refine mtU_sep_pure_intro_l ⟨execThreadPure msB.ms os ts inst, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun msB'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  have hmsB'_eq : msB'_raw = execThreadPure msB.ms os ts inst := by
    cases hmt with
    | exec _ hts' _ _ hfet _ hrel =>
      rw [hos_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
      rw [hexec_det] at hrel; change _ = s' at hrel; rw [hrel]; rfl
    | exec_svc _ hts' _ _ hfet _ _ =>
      rw [hos_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet; exact absurd rfl hnot_svc
    | exec_svc_movprfx _ hts' _ _ hfet _ =>
      rw [hos_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet; exact absurd rfl hnot_svc
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hos_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
    | deliver_sig _ _ hts' _ _ _ hsig' _ =>
      rw [hos_raw] at hts'; cases hts'
      rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdepth _ _ =>
      rw [hos_raw] at hts'; cases hts'
      have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ => rw [hos_raw] at hts'; cases hts'; rw [haw] at hw; cases hw
    | futex_spurious_wake _ hts' _ hw _ _ => rw [hos_raw] at hts'; cases hts'; rw [haw] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ _ => rw [hos_raw] at hts'; cases hts'; rw [haw] at hw; cases hw
  subst hmsB'_eq
  have hss : stepSpec msB.ms os (execThreadPure msB.ms os ts inst) msA k = (msA', k') :=
    hspecFn msB os ts hl hrun hpc haw hva hsig hrel hdit
  rw [hss]
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨?_, fun t ts0 ht0 => ?_⟩
    · change s'.os.rlimits = {}; rw [hos']; exact hsig.1
    · by_cases ht : t = tid
      · subst t
        rw [GhostMtState.threads_applyThreadSingle_self] at ht0
        cases ht0
        change s'.os.sigPending &&& ~~~s'.os.sigMask = 0#64 ∧ s'.os.sigPending &&& ~~~SIGABRT_MASK = 0#64
        rw [hos']; exact hsig.2 tid ts hts
      · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at ht0
        cases invOthers with
        | false => exact hsig.2 t ts0 ht0
        | true =>
          rcases Option.map_eq_some_iff.mp ht0 with ⟨tsPrev, hprev, rfl⟩
          exact hsig.2 t tsPrev hprev
  have hge1 : ms1.shared.groupExit = none := by
    change (match s'.status with | .Running => msB.shared.groupExit | st => some st) = none
    rw [hs'_run]; exact hge
  have hts1 : ms1.threads tid = some {
      regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
      tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
      dit := s'.dit, exclFails := s'.exclFails,
      sve := s'.sve, exclMon := newMon, status := s'.status,
      sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
      clearChildTid := ts.clearChildTid, futexWait := none,
      sigTrampolineDepth := ts.sigTrampolineDepth } :=
    GhostMtState.threads_applyThreadSingle_self msB tid ts s' newMon invOthers
  have hwf1 : MtStateWfU ms1 :=
    mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inl hs'_run) (fun _ _ _ => trivial) (fun _ _ => hs'_run)
  have htr1 : obs.projectTrace ms1.toLinuxOsState.trace = obs.projectTrace msA'.toLinuxOsState.trace := by
    have htrB1 : ms1.toLinuxOsState.trace = msB.toLinuxOsState.trace := by
      change s'.os.trace = msB.shared.trace; rw [hos']; rfl
    rw [htrB1, htr, htrA]
  have hts1_os : ms1.ms.threads os = some {
      regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
      tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0,
      dit := s'.dit, exclFails := s'.exclFails,
      sve := s'.sve, exclMon := newMon, status := s'.status,
      sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
      clearChildTid := ts.clearChildTid, futexWait := none,
      sigTrampolineDepth := ts.sigTrampolineDepth } := by
    change (msB.ms.applyThreadSingle ((msB.osTid tid).getD tid) ts s' newMon invOthers).threads os = _
    rw [hos_getD]; unfold MtState.applyThreadSingle; cases invOthers <;> simp [MtState.invalidateOtherMonitors]
  have hdl1 : RefDeadlockSim prog ms1.ms msA' := refDeadlockSim_of_runnable hts1_os hs'_run rfl
  have hblk1 : blockedRegsPoolU (Extra := Extra) ms1 (ms1.nextTid - 1) =
      blockedRegsPoolU msB (msB.nextTid - 1) :=
    blockedRegsPoolU_applyThreadSingle hts haw
  have hmt1 : mtIsMultiThreaded ms1 = mtIsMultiThreaded msB := rfl
  have hnt1 : ¬ (ms1.nextTid > msB.nextTid) := Nat.lt_irrefl _
  have hwok1 : (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU msB ms1 tid (msB.nextTid - 1) :=
    wokenRegsPoolU_applyThreadSingle
  have htc1 : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) ms1 tid E =
      wpRef prog obs stepSpec tid E pc' := by
    unfold threadContRef
    rw [threadNextU_eq]
    simp only [hge1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hts1]
    rw [hs'_run, hs'_pc]
    rfl
  have hzva1 : ms1.shared.zvaGranule = msB.shared.zvaGranule :=
    execInstPure_zvaGranule inst (msB.toThreadSingle ts)
  have hcl1 : ms1.shared.cacheLine = msB.shared.cacheLine :=
    execInstPure_cacheLine inst (msB.toThreadSingle ts)
  have hupd_m : iprop(ownMtStateAuth (Extra := Extra) msB ∗ ownMtFrag f) ⊢
      |==> iprop(ownMtStateAuth ms1 ∗ ownMtFrag f') :=
    ownMtStateAuth_frag_update hva' hsig1 (hf_upd newMon invOthers) hdisc (hdit_upd newMon invOthers) hmon
      (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr (execInstPure_fpcr_eq inst h_not_msr_fpcr))
      (hmov' := fun hmov => mtMovprfxInv_applyThreadSingle hts hmov
        (execInstPure_pendingMovprfx_none inst (hmov tid ts hts) hnm'))
      (hhw' := fun ff _ hhw =>
        mtHwMonRel_conc_preserved_swap hhw_upd.1 hhw_upd.2.1 hhw_upd.2.2.1 hhw_upd.2.2.2
          hzva1 hcl1 (exclMonPreservedOrCleared_applyThreadSingle hts hnewMon) hhw
          (hcpuf := hcpuf) (hcpu := execInstPure_cpu inst (msB.toThreadSingle ts)))
  have hupd_tc :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
      |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) rem') ∗ Q_tc) := by
    have hex : iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
        iprop(∃ rem : Nat, ownTraceChanAuth tr rem ∗ P_tc) :=
      (Iris.BI.sep_mono (Iris.BI.exists_elim fun rem =>
        Iris.BI.wand_intro (Iris.BI.exists_intro (Ψ := fun rem => iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc)) rem)) .rfl).trans
        (Iris.BI.wand_elim .rfl)
    refine hex.trans (Iris.BI.exists_elim fun rem => htc tr rem)
  have hupd_sp : iprop(ownSpecStateAuth (Extra := Extra) msA k ∗ ownSpecStateFrag msA k) ⊢
      |==> iprop(ownSpecStateAuth msA' k' ∗ ownSpecStateFrag msA' k') :=
    ownSpecState_update msA msA msA' k k k'
  have hbupd_sep : ∀ A B : MtIPropFor Extra, iprop((|==> A) ∗ (|==> B)) ⊢ |==> iprop(A ∗ B) := fun A B =>
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
      (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))))).trans
      Iris.BIUpdate.trans
  have hupd_em : ownExclMonAuth (Extra := Extra) msB ⊢ |==> ownExclMonAuth ms1 := by
    refine exclMon_step_ro hs'_mem (Nat.le_refl _) fun t ts' hts' => ?_
    by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'
      rcases hnewMon with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨ts, hts, rfl⟩
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false => exact Or.inr ⟨ts', hts', rfl⟩
      | true =>
        rcases Option.map_eq_some_iff.mp hts' with ⟨ts0, hts0, rfl⟩
        unfold ThreadState.invalidateExclMonIfChanged
        cases h0 : ts0.exclMon with
        | none => exact Or.inl (by simp)
        | some m =>
          cases hchg : ThreadState.memChangedOnRange msB.shared.mem s'.mem m.addr m.size
          · exact Or.inr ⟨ts0, hts0, by simp [h0, hchg]⟩
          · exact Or.inl (by simp [hchg])
  -- Group the 4 updates + frame
  have hre1 :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag f ∗ P_tc ∗ ownSpecStateFrag msA k ∗
             (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) ∗
            ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            ownSpecStateAuth msA k) ⊢
      iprop((ownMtStateAuth msB ∗ ownMtFrag f) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
            (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k) ∗
            ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) := by
    -- Drop code fragment
    refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
    have h4 : ∀ A1 A2 A3 A4 B1 B2 B3 B4 B5 : MtIPropFor Extra,
        iprop((A1 ∗ A2 ∗ A3 ∗ A4) ∗ (B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5)) ⊢
        iprop((B1 ∗ A1) ∗ (B3 ∗ A2) ∗ (B5 ∗ A3) ∗ B2 ∗ B4 ∗ A4) := fun A1 A2 A3 A4 B1 B2 B3 B4 B5 => by
      have hp2 : ∀ X1 Y1 X2 Y2 : MtIPropFor Extra,
          iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) ⊢ iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) := fun X1 Y1 X2 Y2 =>
        Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
          Iris.BI.sep_assoc.mpr)
      have hB : iprop(B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5) ⊢ iprop(B1 ∗ B3 ∗ B5 ∗ (B2 ∗ B4)) := by
        calc iprop(B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5)
            ⊢ iprop(B1 ∗ B3 ∗ B2 ∗ B4 ∗ B5) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
          _ ⊢ iprop(B1 ∗ B3 ∗ (B2 ∗ B4) ∗ B5) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)
          _ ⊢ iprop(B1 ∗ B3 ∗ B5 ∗ (B2 ∗ B4)) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
      refine (Iris.BI.sep_mono .rfl hB).trans ?_
      refine Iris.BI.sep_comm.mp.trans ?_
      refine (hp2 _ _ _ _).trans (Iris.BI.sep_mono .rfl ((hp2 _ _ _ _).trans (Iris.BI.sep_mono .rfl
        ((hp2 _ _ _ _).trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)))))
    exact h4 _ _ _ _ _ _ _ _ _
  refine hre1.trans ?_
  have hupds :
      iprop((ownMtStateAuth (Extra := Extra) msB ∗ ownMtFrag f) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
            (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k) ∗
            ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) ⊢
      |==> iprop((ownMtStateAuth ms1 ∗ ownMtFrag f') ∗
            ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) rem') ∗ Q_tc) ∗
            (ownSpecStateAuth msA' k' ∗ ownSpecStateFrag msA' k') ∗
            ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
            (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) := by
    have hupd_tail :
        iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded msB) ∗
              (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
              (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) ⊢
        |==> iprop(ownSpawnAuth (mtIsMultiThreaded msB) ∗
              (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
              (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) := by
      have h1 : iprop(blockedRegsPoolU (Extra := Extra) msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ⊢
          |==> iprop(blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth ms1) :=
        (Iris.BI.sep_mono .rfl hupd_em).trans (Iris.BI.sep_comm.mp.trans
          (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp)))
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono h1 .rfl)).trans ?_
      exact (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans
        (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp)))
    refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono hupd_tc (Iris.BI.sep_mono hupd_sp hupd_tail))).trans ?_
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hbupd_sep _ _))).trans
      ((Iris.BI.sep_mono .rfl (hbupd_sep _ _)).trans (hbupd_sep _ _))
  refine hupds.trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro ms1)
  refine mtU_sep_pure_intro_l ⟨hms1_ms, ghostMtStepRel_applyThreadSingle msB tid ts s' newMon invOthers⟩ ?_
  refine mtU_sep_pure_intro_l hadv ?_
  have hfin :
      iprop((ownMtStateAuth (Extra := Extra) ms1 ∗ ownMtFrag f') ∗
            ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) rem') ∗ Q_tc) ∗
            (ownSpecStateAuth msA' k' ∗ ownSpecStateFrag msA' k') ∗
            ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
            (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗ wpRef prog obs stepSpec tid E pc')) ⊢
      iprop(MtRefStateInterpAt prog obs ms1 msA' k' (tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) ∗
            threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms1 tid E ∗
            wokenRegsPoolU msB ms1 tid (msB.nextTid - 1) ∗
            (if ms1.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms1 msB.nextTid ⊤
             else iprop(emp))) := by
    rw [htc1]
    simp only [hnt1, ↓reduceIte]
    have hre2 : ∀ M1 F1 T1 Q1 S1 SF1 Sp1 Blk1 K1 : MtIPropFor Extra,
        iprop((M1 ∗ F1) ∗ (T1 ∗ Q1) ∗ (S1 ∗ SF1) ∗ Sp1 ∗ Blk1 ∗ K1) ⊢
        iprop(((M1 ∗ Sp1 ∗ T1 ∗ Blk1) ∗ S1) ∗ (((K1 ∗ F1) ∗ Q1) ∗ SF1)) :=
      fun M1 F1 T1 Q1 S1 SF1 Sp1 Blk1 K1 => by
        have hp2 : ∀ X1 Y1 X2 Y2 : MtIPropFor Extra,
            iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) ⊢ iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) := fun X1 Y1 X2 Y2 =>
          Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl
            (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
            Iris.BI.sep_assoc.mpr)
        have hrest : iprop((S1 ∗ SF1) ∗ Sp1 ∗ Blk1 ∗ K1) ⊢ iprop(((Sp1 ∗ Blk1) ∗ S1) ∗ (K1 ∗ SF1)) := by
          refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans ?_
          exact Iris.BI.sep_comm.mp.trans (hp2 _ _ _ _)
        have hstep2 : iprop((T1 ∗ Q1) ∗ ((Sp1 ∗ Blk1) ∗ S1) ∗ (K1 ∗ SF1)) ⊢
            iprop(((Sp1 ∗ T1 ∗ Blk1) ∗ S1) ∗ ((K1 ∗ Q1) ∗ SF1)) := by
          refine (hp2 _ _ _ _).trans (Iris.BI.sep_mono ?_ ?_)
          · refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
            exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))
          · exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr))
        refine (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl hrest).trans hstep2)).trans ?_
        refine (hp2 _ _ _ _).trans (Iris.BI.sep_mono ?_ ?_)
        · exact Iris.BI.sep_assoc.mpr
        · calc iprop(F1 ∗ ((K1 ∗ Q1) ∗ SF1))
              ⊢ iprop((F1 ∗ (K1 ∗ Q1)) ∗ SF1) := Iris.BI.sep_assoc.mpr
            _ ⊢ iprop((((K1 ∗ F1) ∗ Q1)) ∗ SF1) :=
                Iris.BI.sep_mono (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)) .rfl
    refine (hre2 _ _ _ _ _ _ _ _ _).trans ?_
    have hsi1 :
        iprop((ownMtStateAuth (Extra := Extra) ms1 ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
               (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) rem') ∗
               (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth ms1)) ∗ ownSpecStateAuth msA' k') ⊢
          MtRefStateInterpAt prog obs ms1 msA' k' (tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) := by
      unfold MtRefStateInterpAt
      rw [← hmt1, ← hblk1]
      have hst1 := mtStateInterpStop_intro (Extra := Extra) (prog := prog)
        (stop := fun m _ => RefStopSim prog obs m msA')
        (tr := tr ++ mtStepEffects prog msB.ms os (execThreadPure msB.ms os ts inst)) hwf1
        (Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge1]))
      simp only [hge1, Option.isNone_none, ↓reduceIte] at hst1
      exact Iris.BI.sep_mono hst1
        (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (mtU_sep_pure_intro_l htr1 (Iris.BI.pure_intro hdl1))))
    have hcont1 :
        iprop((((ownMtFrag (Extra := Extra) f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗
                 wpRef prog obs stepSpec tid E pc') ∗ ownMtFrag f') ∗ Q_tc) ∗ ownSpecStateFrag msA' k') ⊢
          wpRef prog obs stepSpec tid E pc' :=
      (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
    refine (Iris.BI.sep_mono hsi1 hcont1).trans ?_
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ?_))
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwok1 .rfl)
  exact hfin

/-- Concrete pure non-`SVC #0` instruction stutter step (`k + 1 → k`, `msA` unchanged). -/
theorem wpRef_step_pure_stutter {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr}
    {f f' : MtMachineFrag} {P_tc Q_tc : MtIPropFor Extra}
    {msA : MtState} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstrU inst = false)
    (hstep_ok : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      let s' := execInstPure inst (ms.toThreadSingle ts)
      s'.status = .Running ∧
      s'.pc = pc' ∧
      s'.mem = ms.shared.mem ∧
      UserVaMapped s'.mem ∧
      s'.os = (ms.toThreadSingle ts).os ∧
      (∀ newMon invOthers (f_frame : MtMachineFrag),
        UserVaMapped ms.shared.mem →
        MtSigStateInv ms →
        MtMachineRelProp ms (f • f_frame) →
        MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame)) ∧
      (MtTpidrDiscardOnly f → MtTpidrDiscardOnly f') ∧
      (∀ newMon invOthers (f_frame : MtMachineFrag),
        MtDitRel ms (f • f_frame) →
        MtDitRel (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame)) ∧
      (∀ (tr : List Arm64.Effect) (rem : Nat),
        iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
          |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗ Q_tc)))
    (hspecFn : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      stepSpec ms.ms os (execThreadPure ms.ms os ts inst) msA (k + 1) = (msA, k))
    (hmon : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f' := by
      intro _ t
      simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon,
        fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
        fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag]
      repeat (split <;> simp [ExclMonUnknownOnly])
      try (simp [ExclMonUnknownOnly]; rfl))
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by first | assumption | decide)
    (hnm : isMovprfxInstrU inst = false := by first | assumption | decide)
    (hhw_upd : (∀ t, (f'.threads t).exclMonAddr = (f.threads t).exclMonAddr) ∧
      (∀ t, (f'.threads t).concExclMonAddr = (f.threads t).concExclMonAddr) ∧
      f'.zvaGranule = f.zvaGranule ∧ f'.cacheLine = f.cacheLine := by
      refine ⟨fun t => ?_, fun t => ?_, rfl, rfl⟩
      · simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
          apply_ite ThreadCpuFrag.exclMonAddr]
        rfl
      · simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
          apply_ite ThreadCpuFrag.concExclMonAddr]
        rfl)
    (hcpuf : f'.cpuBits = f.cpuBits := by rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag f ∗
          P_tc ∗
          ownSpecStateFrag msA (k + 1) ∗
          (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA k -∗
            wpRef prog obs stepSpec tid E pc')) ⊢
      wpRef prog obs stepSpec tid E pc :=
  wpRef_step_pure_core halign hdec hnot_svc hnot_stxr (Or.inr ⟨rfl, Nat.lt_succ_self k⟩) rfl hstep_ok hspecFn hmon hnot_ldxr h_not_msr_fpcr hdet hnm hhw_upd (hcpuf := hcpuf)

/-- Concrete pure non-`SVC #0` instruction lockstep (`MtStepsPlus prog msA msA'`, resetting stutter
    budget to `k'`, preserving projected OS trace). -/
theorem wpRef_step_pure_lockstep {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr}
    {f f' : MtMachineFrag} {P_tc Q_tc : MtIPropFor Extra}
    {msA msA' : MtState} {k k' : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstrU inst = false)
    (hspec : MtStepsPlus prog msA msA')
    (htrA : obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace)
    (hstep_ok : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      let s' := execInstPure inst (ms.toThreadSingle ts)
      s'.status = .Running ∧
      s'.pc = pc' ∧
      s'.mem = ms.shared.mem ∧
      UserVaMapped s'.mem ∧
      s'.os = (ms.toThreadSingle ts).os ∧
      (∀ newMon invOthers (f_frame : MtMachineFrag),
        UserVaMapped ms.shared.mem →
        MtSigStateInv ms →
        MtMachineRelProp ms (f • f_frame) →
        MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame)) ∧
      (MtTpidrDiscardOnly f → MtTpidrDiscardOnly f') ∧
      (∀ newMon invOthers (f_frame : MtMachineFrag),
        MtDitRel ms (f • f_frame) →
        MtDitRel (ms.applyThreadSingle tid ts s' newMon invOthers) (f' • f_frame)) ∧
      (∀ (tr : List Arm64.Effect) (rem : Nat),
        iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
          |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗ Q_tc)))
    (hspecFn : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState),
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) →
      stepSpec ms.ms os (execThreadPure ms.ms os ts inst) msA k = (msA', k'))
    (hmon : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f' := by
      intro _ t
      simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon,
        fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
        fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag]
      repeat (split <;> simp [ExclMonUnknownOnly])
      try (simp [ExclMonUnknownOnly]; rfl))
    (hnot_ldxr : isExclLoadInstrU inst = false := by decide)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstrU inst = true := by first | assumption | decide)
    (hnm : isMovprfxInstrU inst = false := by first | assumption | decide)
    (hhw_upd : (∀ t, (f'.threads t).exclMonAddr = (f.threads t).exclMonAddr) ∧
      (∀ t, (f'.threads t).concExclMonAddr = (f.threads t).concExclMonAddr) ∧
      f'.zvaGranule = f.zvaGranule ∧ f'.cacheLine = f.cacheLine := by
      refine ⟨fun t => ?_, fun t => ?_, rfl, rfl⟩
      · simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
          apply_ite ThreadCpuFrag.exclMonAddr]
        rfl
      · simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
          apply_ite ThreadCpuFrag.concExclMonAddr]
        rfl)
    (hcpuf : f'.cpuBits = f.cpuBits := by rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag f ∗
          P_tc ∗
          ownSpecStateFrag msA k ∗
          (ownMtFrag f' -∗ Q_tc -∗ ownSpecStateFrag msA' k' -∗
            wpRef prog obs stepSpec tid E pc')) ⊢
      wpRef prog obs stepSpec tid E pc :=
  wpRef_step_pure_core halign hdec hnot_svc hnot_stxr (Or.inl hspec) htrA hstep_ok hspecFn hmon hnot_ldxr h_not_msr_fpcr hdet hnm hhw_upd (hcpuf := hcpuf)

private theorem mtMachineRelProp_setThread_groupExitR {ms ms' : GhostMtState} {tid os : Tid}
    {ts ts' : ThreadState} {st : ExecStatus}
    (hts : ms.threads tid = some ts)
    (hmain_os : tid = mainTid ↔ os = mainTid)
    (hshared : ms'.shared = { ms.shared with groupExit := some st })
    (hth : ∀ t, ms'.threads t = if t == tid then some ts' else ms.threads t)
    (hraw_main : ms'.ms.threads mainTid = if mainTid == os then some ts' else ms.ms.threads mainTid)
    (hos_raw : ms.ms.threads os = some ts)
    (hregs : machineRegsOfThread ts' = machineRegsOfThread ts)
    (htp : ts'.tpidrEl0 = ts.tpidrEl0)
    (hef : ts'.exclFails = ts.exclFails)
    (hsa : ts'.sigAltStack = ts.sigAltStack)
    (hsm : ts'.sigMask = ts.sigMask)
    (hsp : ts'.sigPending = ts.sigPending)
    (f : MtMachineFrag) (hrel : MtMachineRelProp ms f) :
    MtMachineRelProp ms' f := by
  have hts'_eq : ms'.threads tid = some ts' := by rw [hth tid]; simp
  have hmem : ms'.shared.mem = ms.shared.mem := by rw [hshared]
  have hos_eq : ms'.toLinuxOsState = ms.toLinuxOsState := by
    change ms'.ms.toLinuxOsState = ms.ms.toLinuxOsState
    unfold MtState.toLinuxOsState AsmCore.Process.toLinuxOsState SharedLinuxState.toLinuxOsState
    have hsh : ms'.ms.shared = { ms.ms.shared with groupExit := some st } := hshared
    rw [hsh, hraw_main]
    by_cases hm : mainTid = os
    · subst hm; simp [hos_raw, hsa, hsm, hsp]
    · simp [beq_eq_false_iff_ne.mpr hm]
  have hic_eq : ms'.shared.icache = ms.shared.icache := by rw [hshared]
  have _ := hmain_os
  refine ⟨fun t hne => ?_, hrel.2.1, ?_, ?_, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩
  · obtain ⟨ts0, hts0, htr0⟩ := hrel.1 t hne
    by_cases ht : t = tid
    · subst t; rw [hts] at hts0; cases hts0
      rcases htr0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨ts', hts'_eq, by rwa [hregs], by rwa [htp], by rwa [hef], by rwa [hsa],
        by rwa [hsm], by rwa [hsp], h7, h8, h9⟩
    · exact ⟨ts0, by rw [hth t]; simp [ht, hts0], htr0⟩
  · simpa [hmem, hos_eq] using hrel.2.2.1
  · exact ⟨fun a ag hc => hic_eq ▸ hrel.2.2.2.1.1 a ag hc,
      fun a r hr => by simpa [hmem, hic_eq] using hrel.2.2.2.1.2 a r hr⟩

/-- Concrete `SYS_exit_group` refinement step (`wpRef_step_exit_group`): closes `wpRef` when the
    implementation exits with `rb.x0 &&& 0xff#64` and `msA` advances to `(msA1, k1)` with a matching
    `MtSteps prog msA1 msA'` termination witness. -/
theorem wpRef_step_exit_group {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {P_tc : MtIPropFor Extra}
    {msA msA1 : MtState} {k k1 : Nat}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hadv : MtStepsPlus prog msA msA1 ∨ (msA1 = msA ∧ k1 < k))
    (htrA1 : obs.projectTrace msA1.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace)
    (hTc : ∀ (ms ms' : MtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect) (rem : Nat),
      ms.threads os = some ts →
      MtExitGroupStep ms os ts ms' →
      ms'.shared.fs.entries = entries →
      iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
        |==> iprop(∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms os ms') rem'))
    (hspecExit : ∀ (ms ms' : MtState) (os : Tid) (ts : ThreadState),
      ms.threads os = some ts →
      MtExitGroupStep ms os ts ms' →
      ms'.shared.fs.entries = entries →
      obs.projectTrace ms.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace →
      stepSpec ms os ms' msA k = (msA1, k1) ∧
      ∃ msA' outA,
        MtSteps prog msA1 msA' ∧
        ProcessTerminatedOutcome msA' outA ∧
        obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace ms'.toLinuxOsState.trace ∧
        obs.outcome outA = obs.outcome {
          exitCode := rb.x0 &&& 0xff#64, signal := none,
          stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          P_tc ∗
          ownSpecStateFrag msA k) ⊢
      wpRef prog obs stepSpec tid E pc := by
  refine wpOneStepRef_intro_running fun msB msA0 k0 os ts tr hwf hge hl hrun hpc haw htr => ?_
  have hts : msB.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_raw : msB.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hos_getD : (msB.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragStdout outBytes)) ∗
             ownMtFrag (atTid tid (fragStderr errBytes)) ∗
             ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
             P_tc ∗ ownSpecStateFrag msA k) ∗
            ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            ownSpecStateAuth msA0 k0) ⊢
        ⌜(msA0 = msA ∧ k0 = k) ∧ UserVaMapped msB.shared.mem ∧ MtSigStateInv msB ∧ MtMovprfxInv msB ∧
         prog.fetchState (msB.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb ∧
         ProcessOutcome.traceStreamBytes .stdout msB.shared.trace = outBytes ∧
         ProcessOutcome.traceStreamBytes .stderr msB.shared.trace = errBytes ∧
         msB.shared.fs.entries = entries⌝ := by
    refine (Iris.BI.and_intro ?_ ?_).trans Iris.BI.pure_and.mp
    · refine (Iris.BI.sep_mono
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)))))
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)))).trans ?_
      exact Iris.BI.sep_comm.mp.trans (ownSpecState_agree msA0 msA k0 k)
    · have hdrop :
          iprop((ownMtFrag (Extra := Extra) (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
                 ownMtFrag (atTid tid (fragRegs rb)) ∗
                 ownMtFrag (atTid tid (fragStdout outBytes)) ∗
                 ownMtFrag (atTid tid (fragStderr errBytes)) ∗
                 ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
                 P_tc ∗ ownSpecStateFrag msA k) ∗
                ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
                ownSpecStateAuth msA0 k0) ⊢
          iprop(ownMtStateAuth (Extra := Extra) msB ∗
                ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU)) •
                  (atTid tid (fragRegs rb) •
                   (atTid tid (fragStdout outBytes) •
                    (atTid tid (fragStderr errBytes) •
                     atTid tid (fragFsEntries dq entries)))))) := by
        rw [ownMtFrag_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
        exact (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))))
          Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
      refine (hdrop.trans (Iris.BI.and_intro (ownMtStateAuth_frag_agree msB _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv msB)))).trans ?_
      refine Iris.BI.pure_elim_left fun ⟨hva, hsig, hrel⟩ => Iris.BI.pure_elim' fun hmov_inv => ?_
      have hfetch := fetchState_of_mtRelR (prog := prog) hts hpc halign decode_svc0WordU hrel
      have hrest1 := mtMachineRelProp_mono_rightR hrel
      have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
      simp only [projectTid_op, projectTid_atTid] at hs1
      have hrb : MachineRegs.ofState (msB.toThreadSingle ts) = rb :=
        (exclOptRel_op_some_frame_none hs1.1).2
      have hrest2 := machineRelProp_mono hs1 ⟨_, ORA.comm⟩
      have hout : ProcessOutcome.traceStreamBytes .stdout msB.shared.trace = outBytes :=
        (exclOptRel_op_some_frame_none hrest2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
      have hrest3 := machineRelProp_mono hrest2 ⟨_, ORA.comm⟩
      have herr : ProcessOutcome.traceStreamBytes .stderr msB.shared.trace = errBytes :=
        (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
      have hrest4 := machineRelProp_mono hrest3 ⟨_, ORA.comm⟩
      have hfs_rel : msB.shared.fs.entries = entries := by
        rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _, _, _⟩
        obtain ⟨v, hvEq, hvRel⟩ := hr_fs4.2
        have hv : FsView.plain entries = v :=
          DiscreteVal.mk.inj (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hvEq))
        subst hv
        exact hvRel.1
      exact Iris.BI.pure_intro ⟨hva, hsig, hmov_inv, hfetch, hrb, hout, herr, hfs_rel⟩
  refine (assert_pure_ref hagree).trans
    (mtU_sep_pure_elim_l fun ⟨⟨hmsA_eq, hk_eq⟩, hva, hsig, hmov_inv, hfetch, hrb, hout, herr, hent⟩ => ?_)
  subst msA0; subst k0
  have hmov_ts : ts.sve.pendingMovprfx = none := hmov_inv tid ts hts
  have hx8 : (msB.toThreadSingle ts).readReg64 Reg.x8 = SYS_EXIT_GROUP := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (msB.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  let code : BitVec 64 := rb.x0 &&& 0xff#64
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
  let mkMsRaw (sve' : SveState) : MtState := {
    shared := { msB.shared with groupExit := some (.Exited code) }
    threads := fun t => if t == os then some (mkTs sve') else msB.ms.threads t }
  let mkMs (sve' : SveState) : GhostMtState :=
    msB.exitThread tid (mkTs sve') msB.shared.mem false (some (.Exited code))
  have hmkMs_ms : ∀ sve', (mkMs sve').ms = mkMsRaw sve' := fun sve' => by
    unfold mkMs GhostMtState.exitThread mkMsRaw
    simp only [hos_getD, Bool.false_eq_true, ↓reduceIte]
  have hmkMs_threads : ∀ sve' t, (mkMs sve').threads t = if t == tid then some (mkTs sve') else msB.threads t := by
    intro sve' t
    unfold mkMs GhostMtState.threads GhostMtState.exitThread
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ht : (t == tid) = true
    · simp [ht]
    · simp [ht]
  have hsvc_iff : ∀ ms', MtSvcStep prog msB.ms os ts ms' ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧ ms' = mkMsRaw sve' := fun ms' => by
    unfold MtSvcStep MtExitGroupStep
    have h1 : (SYS_EXIT_GROUP == SYS_CLONE) = false := by decide
    have h2 : (SYS_EXIT_GROUP == SYS_EXIT) = false := by decide
    simp only [hthreads, hx8, hx0, h1, h2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have hstep1 : MtStep prog msB.ms os (mkMsRaw ts.sve) :=
    MtStep.exec_svc hge hos_raw hrun haw hfetch hmov_ts ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov_ts, rfl⟩)
  refine mtU_sep_pure_intro_l ⟨mkMsRaw ts.sve, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun msB'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧ msB'_raw = mkMsRaw sve' := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc _ =>
      rw [hos_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hos_raw] at hts'; cases hts'; exact (hsvc_iff msB'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hos_raw] at hts'; cases hts'; rw [hmov_ts] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hos_raw] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
    | deliver_sig _ _ hts' _ _ _ hsig' _ =>
      rw [hos_raw] at hts'; cases hts'
      rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdepth _ _ =>
      rw [hos_raw] at hts'; cases hts'
      have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ => rw [hos_raw] at hts'; cases hts'; rw [haw] at hw; cases hw
    | futex_spurious_wake _ hts' _ hw _ _ => rw [hos_raw] at hts'; cases hts'; rw [haw] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ _ => rw [hos_raw] at hts'; cases hts'; rw [haw] at hw; cases hw
  rcases hex with ⟨sve', hsve', hsve_mp', rfl⟩
  have hexit : MtExitGroupStep msB.ms os ts (mkMsRaw sve') := by
    unfold MtExitGroupStep; exact ⟨sve', hsve', hsve_mp', by simp [mkMsRaw, mkTs, hx0, code]⟩
  obtain ⟨hss, msA', outA, hstA, htermA, htrA', houtA⟩ :=
    hspecExit msB.ms (mkMsRaw sve') os ts hos_raw hexit hent htr
  rw [hss]
  have hge' : (mkMs sve').shared.groupExit = some (.Exited code) := rfl
  have hsig' : MtSigStateInv (mkMs sve') := by
    refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
    rw [hmkMs_threads sve' t] at ht0
    by_cases ht : t = tid
    · subst t; simp at ht0; subst ht0; exact hsig.2 tid ts hts
    · simp [ht] at ht0; exact hsig.2 t ts0 ht0
  have hwf' : MtStateWfU (mkMs sve') := by
    obtain ⟨h1, hlt⟩ := mtStateWfU_tid_bounds hwf hts
    have hne0 : tid ≠ 0 := by unfold mainTid at h1; exact Nat.ne_of_gt h1
    refine ⟨hwf.1, by rw [hmkMs_threads]; simp [hne0.symm, hwf.2.1], fun t ht => ?_, fun t ts0 ht0 hnr0 => ?_,
      fun t ts0 hne ht0 => ?_, by simp [mkMs, GhostMtState.exitThread, GhostMtState.shared],
      (fun hnone => by cases hnone),
      GhostMtState.coupled_exitThread (mtStateWfU_coupled hwf) hl hrun (by simp [mkTs]),
      fun t ts0 ht0 => ?_,
      by change msB.shared.sharedSigPending = 0#64; exact mtStateWfU_sharedSigPending hwf,
      by change msB.shared.monoNs = none; exact mtStateWfU_monoNs hwf⟩
    · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
      rw [hmkMs_threads]; simp [hne, hwf.2.2.1 t ht]
    · rw [hmkMs_threads] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; rfl
      · simp [ht] at ht0; exact hwf.2.2.2.1 t ts0 ht0 hnr0
    · rw [hmkMs_threads] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0; exact hwf.2.2.2.2.1 tid ts hne hts
      · simp [ht] at ht0; exact hwf.2.2.2.2.1 t ts0 hne ht0
    · rw [hmkMs_threads] at ht0
      by_cases ht : t = tid
      · subst t; simp at ht0; subst ht0
        change ts.sigTrampolineDepth = 0
        exact mtStateWfU_sigTrampolineDepth hwf hts
      · simp [ht] at ht0; exact mtStateWfU_sigTrampolineDepth hwf ht0
  have htermB : ProcessTerminatedOutcome (mkMsRaw sve')
      { exitCode := code, signal := none, stdout := outBytes, stderr := errBytes, fs := (mkMsRaw sve').shared.fs } :=
    Or.inl ⟨code, rfl, by
      unfold ProcessOutcome.ofOsState
      simp [MtState.toLinuxOsState, mkMsRaw, hout, herr]⟩
  have hstop' : RefStopSim prog obs (mkMsRaw sve') msA1 :=
    Or.inl ⟨_, htermB, msA', outA, hstA, htermA, htrA', houtA⟩
  have htr' : obs.projectTrace (mkMs sve').toLinuxOsState.trace = obs.projectTrace msA1.toLinuxOsState.trace := by
    change obs.projectTrace msB.toLinuxOsState.trace = _
    rw [htr, htrA1]
  have hdl' : RefDeadlockSim prog (mkMs sve').ms msA1 := refDeadlockSim_of_groupExit hge'
  have hupd_m : ownMtStateAuth (Extra := Extra) msB ⊢ |==> ownMtStateAuth (mkMs sve') := by
    have hunit : ∀ f_frame : MtMachineFrag, ({} : MtMachineFrag) • f_frame = f_frame :=
      fun _ => UORA.unit_left_id
    have hregs_mk : machineRegsOfThread (mkTs sve') = machineRegsOfThread ts := by
      unfold machineRegsOfThread MachineRegs.ofState MtState.toThreadSingle mkTs; rfl
    have h0 := ownMtStateAuth_frag_update (Extra := Extra) (ms := msB) (ms' := mkMs sve') (f := {}) (f' := {})
      hva hsig'
      (fun f_frame _ _ hrel_f => by
        rw [hunit] at hrel_f ⊢
        exact mtMachineRelProp_setThread_groupExitR hts ((mtStateWfU_coupled hwf).1 tid os ts hl) rfl
          (hmkMs_threads sve') (by rw [hmkMs_ms]) hos_raw
          hregs_mk rfl rfl rfl rfl rfl f_frame hrel_f)
      (fun h => h)
      (fun f_frame hdit t hne => by
        rw [hunit] at hne ⊢
        obtain ⟨ts0, hts0, hd⟩ := hdit t (by rwa [hunit])
        rw [hunit] at hd
        by_cases ht : t = tid
        · subst t; rw [hts] at hts0; cases hts0; exact ⟨mkTs sve', by rw [hmkMs_threads]; simp, hd⟩
        · exact ⟨ts0, by rw [hmkMs_threads]; simp [ht, hts0], hd⟩)
      (fun h => h)
      (hfpcr' := fun hfpcr t ts0 ht0 => by
        rw [hmkMs_threads] at ht0
        by_cases h : t = tid
        · subst h; simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hfpcr t ts hts
        · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hfpcr t ts0 ht0)
      (hmov' := fun hmov t ts0 ht0 => by
        rw [hmkMs_threads] at ht0
        by_cases h : t = tid
        · subst h; simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hsve_mp'
        · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hmov t ts0 ht0)
      (hhw' := fun ff _ hhw => by
        rw [hunit] at hhw ⊢
        refine mtHwMonRel_conc_of_shared_eq (ms := msB) (ms' := mkMs sve') rfl rfl (fun t ts0 ht0 => ?_) hhw
        rw [hmkMs_threads] at ht0
        by_cases h : t = tid
        · subst h; simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at ht0
          subst ht0; exact Or.inl rfl
        · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte] at ht0
          exact Or.inr ⟨ts0, ht0, rfl⟩)
    exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (by rw [ownMtFrag_unit]))).trans
      (h0.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))
  have hupd_tc :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
      |==> iprop(∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') := by
    have hex : iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
        iprop(∃ rem : Nat, ownTraceChanAuth tr rem ∗ P_tc) :=
      (Iris.BI.sep_mono
        (Iris.BI.exists_elim fun rem => Iris.BI.wand_intro
          (Iris.BI.exists_intro (Ψ := fun rem => iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc)) rem)) .rfl).trans
        (Iris.BI.wand_elim .rfl)
    exact hex.trans (Iris.BI.exists_elim fun rem => hTc msB.ms (mkMsRaw sve') os ts tr rem hos_raw hexit hent)
  have hupd_sp : iprop(ownSpecStateAuth (Extra := Extra) msA k ∗ ownSpecStateFrag msA k) ⊢
      |==> ownSpecStateAuth msA1 k1 :=
    (ownSpecState_update msA msA msA1 k k k1).trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left)
  have hbupd_sep : ∀ A B : MtIPropFor Extra, iprop((|==> A) ∗ (|==> B)) ⊢ |==> iprop(A ∗ B) := fun A B =>
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
      (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))))).trans
      Iris.BIUpdate.trans
  have hdrop :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragStdout outBytes)) ∗
             ownMtFrag (atTid tid (fragStderr errBytes)) ∗
             ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
             P_tc ∗ ownSpecStateFrag msA k) ∗
            ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
            ownSpecStateAuth msA k) ⊢
      iprop(ownMtStateAuth msB ∗
            ownSpawnAuth (mtIsMultiThreaded msB) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
            (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k)) := by
    have hL :
        iprop(ownMtFrag (Extra := Extra) (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragStdout outBytes)) ∗
              ownMtFrag (atTid tid (fragStderr errBytes)) ∗
              ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
              P_tc ∗ ownSpecStateFrag msA k) ⊢
        iprop(P_tc ∗ ownSpecStateFrag msA k) :=
      Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)))
    have hR :
        iprop(ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              (blockedRegsPoolU msB (msB.nextTid - 1) ∗ ownExclMonAuth msB) ∗
              ownSpecStateAuth msA k) ⊢
        iprop(ownMtStateAuth msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ownSpecStateAuth msA k) :=
      Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))
    refine (Iris.BI.sep_mono hL hR).trans ?_
    have hsh : ∀ A B M Sp T S : MtIPropFor Extra,
        iprop((A ∗ B) ∗ (M ∗ Sp ∗ T ∗ S)) ⊢ iprop(M ∗ Sp ∗ (T ∗ A) ∗ (S ∗ B)) := fun A B M Sp T S => by
      have hp2 : ∀ X1 Y1 X2 Y2 : MtIPropFor Extra,
          iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) ⊢ iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) := fun X1 Y1 X2 Y2 =>
        Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
          Iris.BI.sep_assoc.mpr)
      refine Iris.BI.sep_comm.mp.trans ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)))
      exact hp2 T S A B
    exact hsh _ _ _ _ _ _
  refine hdrop.trans ?_
  have hupds :
      iprop(ownMtStateAuth (Extra := Extra) msB ∗
            ownSpawnAuth (mtIsMultiThreaded msB) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
            (ownSpecStateAuth msA k ∗ ownSpecStateFrag msA k)) ⊢
      |==> iprop(ownMtStateAuth (mkMs sve') ∗
            ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
            (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
            ownSpecStateAuth msA1 k1) := by
    have hmt_eq : mtIsMultiThreaded (mkMs sve') = mtIsMultiThreaded msB := rfl
    rw [hmt_eq]
    refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hupd_tc hupd_sp))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hbupd_sep _ _))).trans ?_
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans
      (Iris.BIUpdate.mono Iris.BI.sep_comm.mp)))).trans (hbupd_sep _ _)
  refine hupds.trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro (mkMs sve'))
  refine mtU_sep_pure_intro_l ⟨hmkMs_ms sve', ghostMtStepRel_exitThread msB tid (mkTs sve') msB.shared.mem false (some (.Exited code))⟩ ?_
  refine mtU_sep_pure_intro_l hadv ?_
  have hdone : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) (mkMs sve') tid E = iprop(emp) := by
    unfold threadContRef; rw [threadNextU_eq]; simp [hge', threadContRefOf]
  have hnt' : ¬ ((mkMs sve').nextTid > msB.nextTid) := Nat.lt_irrefl _
  have hwok' : (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU msB (mkMs sve') tid (msB.nextTid - 1) := by
    refine wokenRegsPoolU_trivial fun t _ _ hne => ?_
    rw [wokenRegOfThreadU_eq]
    have hth_eq : (mkMs sve').threads t = msB.threads t := by
      rw [hmkMs_threads]; simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    rw [hth_eq]
    simp only [hne, ↓reduceIte]
    cases msB.threads t with
    | none => rfl
    | some ts0 =>
      cases hfw0 : ts0.futexWait <;> simp [hfw0]
  rw [hdone]
  simp only [hnt', ↓reduceIte]
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) (mkMs sve') ∗
            ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
            (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
            ownSpecStateAuth msA1 k1) ⊢
        MtRefStateInterpAt prog obs (mkMs sve') msA1 k1 (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) := by
    unfold MtRefStateInterpAt
    have hst' := mtStateInterpStop_intro (Extra := Extra) (prog := prog)
      (stop := fun m _ => RefStopSim prog obs m msA1)
      (tr := tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) hwf'
      (Or.inr (by rw [hmkMs_ms]; exact hstop'))
    simp only [hge', Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hst'
    have hpack :
        iprop(ownMtStateAuth (Extra := Extra) (mkMs sve') ∗
              ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
              (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
              ownSpecStateAuth msA1 k1) ⊢
        iprop((ownMtStateAuth (mkMs sve') ∗
               ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
               (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
               iprop(emp) ∗ iprop(emp)) ∗
              ownSpecStateAuth msA1 k1) := by
      calc iprop(ownMtStateAuth (mkMs sve') ∗ ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
                 (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
                 ownSpecStateAuth msA1 k1)
          ⊢ iprop(ownMtStateAuth (mkMs sve') ∗ ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
                  ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
                    iprop(emp) ∗ iprop(emp)) ∗
                  ownSpecStateAuth msA1 k1) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
              (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)) .rfl))
        _ ⊢ iprop(ownMtStateAuth (mkMs sve') ∗
                  ((ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
                    ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
                      iprop(emp) ∗ iprop(emp))) ∗
                   ownSpecStateAuth msA1 k1)) :=
            Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
        _ ⊢ iprop((ownMtStateAuth (mkMs sve') ∗
                   ownSpawnAuth (mtIsMultiThreaded (mkMs sve')) ∗
                   (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog msB.ms os (mkMsRaw sve')) rem') ∗
                   iprop(emp) ∗ iprop(emp)) ∗
                  ownSpecStateAuth msA1 k1) := Iris.BI.sep_assoc.mpr
    refine hpack.trans (Iris.BI.sep_mono hst' ?_)
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (mtU_sep_pure_intro_l htr' (Iris.BI.pure_intro hdl')))
  refine hsi'.trans (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ?_))
  refine Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwok' .rfl)

/-- Lockstep `SYS_exit_group` convenience rule where `msA` steps directly (`MtStepsPlus prog msA msA'`)
    to its matching terminated state `msA'`. -/
theorem wpRef_step_exit_group_lockstep {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {P_tc : MtIPropFor Extra}
    {msA msA' : MtState} {k k' : Nat} {outA : ProcessOutcome}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hspec : MtStepsPlus prog msA msA')
    (htermA : ProcessTerminatedOutcome msA' outA)
    (htrA' : obs.projectTrace msA'.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace)
    (hTc : ∀ (ms ms' : MtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect) (rem : Nat),
      ms.threads os = some ts →
      MtExitGroupStep ms os ts ms' →
      ms'.shared.fs.entries = entries →
      iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
        |==> iprop(∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms os ms') rem'))
    (hspecFn : ∀ (ms ms' : MtState) (os : Tid) (ts : ThreadState),
      ms.threads os = some ts →
      MtExitGroupStep ms os ts ms' →
      ms'.shared.fs.entries = entries →
      stepSpec ms os ms' msA k = (msA', k') ∧
      obs.outcome outA = obs.outcome {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          P_tc ∗
          ownSpecStateFrag msA k) ⊢
      wpRef prog obs stepSpec tid E pc :=
  wpRef_step_exit_group hthreads halign hnr (Or.inl hspec) htrA' hTc
    fun ms ms' os ts hts hex hent htr => by
      obtain ⟨hss, hout⟩ := hspecFn ms ms' os ts hts hex hent
      have htrB' : ms'.toLinuxOsState.trace = ms.toLinuxOsState.trace := by
        rcases hex with ⟨_, _, _, hms'⟩; rw [hms']; rfl
      exact ⟨hss, msA', outA, .refl msA', htermA, by rw [htrA', ← htr, htrB'], hout⟩

/-! ## Part 4: Refinement Adequacy (`refines_adequacy` & `elfRefines_adequacy`) -/

/-- Separating conjunction of `threadContRef ... (wpRef ...) ms t ⊤` for all `1 ≤ t ≤ k`. -/
private def threadPoolWpRef {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (ms : GhostMtState) : Nat → MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(threadPoolWpRef prog obs stepSpec ms k ∗
      threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (k + 1) ⊤)

/-- Thread-pool separating conjunction over `1 ≤ t ≤ k` skipping thread `skip`. -/
private def threadPoolWpRefSkip {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (ms : GhostMtState) (skip : Tid) : Nat → MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(threadPoolWpRefSkip prog obs stepSpec ms skip k ∗
      (if k + 1 = skip then iprop(emp)
       else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (k + 1) ⊤))

private theorem threadPoolWpRefSkip_eq_of_lt {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {ms : GhostMtState} {skip k : Nat} (hlt : k < skip) :
    threadPoolWpRefSkip (Extra := Extra) prog obs stepSpec ms skip k =
      threadPoolWpRef prog obs stepSpec ms k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hne : m + 1 ≠ skip := by omega
    change iprop(threadPoolWpRefSkip prog obs stepSpec ms skip m ∗
        (if m + 1 = skip then iprop(emp)
         else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤)) =
      iprop(threadPoolWpRef prog obs stepSpec ms m ∗
        threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤)
    rw [ih (by omega), ite_eq_right (fun h => absurd h hne)]

private theorem threadPoolWpRef_split {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {ms : GhostMtState} {k tid : Nat}
    (h1 : 1 ≤ tid) (hle : tid ≤ k) :
    threadPoolWpRef (Extra := Extra) prog obs stepSpec ms k ⊣⊢
      iprop(threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms tid ⊤ ∗
            threadPoolWpRefSkip prog obs stepSpec ms tid k) := by
  induction k with
  | zero => exact absurd hle (Nat.not_le_of_gt h1)
  | succ m ih =>
    change iprop(threadPoolWpRef prog obs stepSpec ms m ∗
        threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤) ⊣⊢
      iprop(threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms tid ⊤ ∗
        (threadPoolWpRefSkip prog obs stepSpec ms tid m ∗
          (if m + 1 = tid then iprop(emp)
           else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤)))
    by_cases heq : m + 1 = tid
    · subst heq
      simp only [↓reduceIte, threadPoolWpRefSkip_eq_of_lt (Nat.lt_succ_self m)]
      exact ⟨Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr),
             (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp).trans Iris.BI.sep_comm.mp⟩
    · simp only [heq, ↓reduceIte]
      have hih := ih (by omega)
      constructor
      · exact (Iris.BI.sep_mono hih.1 .rfl).trans Iris.BI.sep_assoc.mp
      · exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hih.2 .rfl)

private theorem threadPoolWpRefSkip_congr {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {ms1 ms2 : GhostMtState} {skip k : Nat}
    (heq : ∀ t, 1 ≤ t → t ≤ k → t ≠ skip → threadNextU ms1 t = threadNextU ms2 t) :
    threadPoolWpRefSkip (Extra := Extra) prog obs stepSpec ms1 skip k =
      threadPoolWpRefSkip prog obs stepSpec ms2 skip k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change iprop(threadPoolWpRefSkip prog obs stepSpec ms1 skip m ∗
        (if m + 1 = skip then iprop(emp)
         else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms1 (m + 1) ⊤)) =
      iprop(threadPoolWpRefSkip prog obs stepSpec ms2 skip m ∗
        (if m + 1 = skip then iprop(emp)
         else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms2 (m + 1) ⊤))
    rw [ih (fun t h1 hle hne => heq t h1 (Nat.le_succ_of_le hle) hne)]
    by_cases hskip : m + 1 = skip
    · simp [hskip]
    · simp only [hskip, ↓reduceIte]
      have htn := heq (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) hskip
      unfold threadContRef
      rw [htn]

private theorem threadPoolWpRef_of_groupExit {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {ms : GhostMtState} {st : ExecStatus}
    (hge : ms.shared.groupExit = some st) (k : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢ threadPoolWpRef prog obs stepSpec ms k := by
  induction k with
  | zero => exact .rfl
  | succ m ih =>
    change (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(threadPoolWpRef prog obs stepSpec ms m ∗
        threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤)
    have hdone : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤ =
        iprop(emp) := by
      unfold threadContRef
      rw [threadNextU_eq]
      simp [hge, threadContRefOf]
    rw [hdone]
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono ih .rfl)

private theorem threadPoolWpRefSkip_step_woken {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {ms ms' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid →
      iprop(threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) ms t ⊤ ∗
            wokenRegOfThreadU ms ms' tid t) ⊢
        threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms' t ⊤) :
    iprop(threadPoolWpRefSkip (Extra := Extra) prog obs stepSpec ms tid k ∗
          wokenRegsPoolU ms ms' tid k) ⊢
      threadPoolWpRefSkip prog obs stepSpec ms' tid k := by
  induction k with
  | zero => exact Iris.BI.sep_elim_left
  | succ m ih =>
    rw [wokenRegsPoolU_succ]
    change iprop((threadPoolWpRefSkip prog obs stepSpec ms tid m ∗
        (if m + 1 = tid then iprop(emp)
         else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms (m + 1) ⊤)) ∗
        (wokenRegsPoolU ms ms' tid m ∗ wokenRegOfThreadU ms ms' tid (m + 1))) ⊢
      iprop(threadPoolWpRefSkip prog obs stepSpec ms' tid m ∗
        (if m + 1 = tid then iprop(emp)
         else threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms' (m + 1) ⊤))
    have hre : ∀ A B C D : MtIPropFor Extra, iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
      fun A B C D =>
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
            ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
          Iris.BI.sep_assoc.mpr)
    refine (hre _ _ _ _).trans (Iris.BI.sep_mono (ih fun t h1 hle hne =>
      h t h1 (Nat.le_succ_of_le hle) hne) ?_)
    by_cases heq : m + 1 = tid
    · simp only [heq, ↓reduceIte]; exact Iris.BI.sep_elim_left
    · simp only [heq, ↓reduceIte]
      exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) heq

private theorem blockedRegsPoolU_remove_blocked {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState} {uaddr : BitVec 64} {k : Nat}
    (h1 : 1 ≤ tid) (hle : tid ≤ k)
    (hts : ms.threads tid = some ts) (hrun : ts.status = .Running)
    (hfw : ts.futexWait = some uaddr) (hfw' : ts'.futexWait = none) :
    blockedRegsPoolU (Extra := Extra) ms k ⊢
      iprop(blockedRegsPoolU (ms.setThread tid ts') k ∗
            ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) := by
  induction k with
  | zero => exact absurd hle (Nat.not_le_of_gt h1)
  | succ m ih =>
    rw [blockedRegsPoolU_succ, blockedRegsPoolU_succ]
    by_cases heq : m + 1 = tid
    · subst heq
      have hpool_eq : blockedRegsPoolU (Extra := Extra) (ms.setThread (m + 1) ts') m =
          blockedRegsPoolU ms m := by
        refine blockedRegsPoolU_congr fun t _ hle_t => ?_
        have hne : t ≠ m + 1 := by omega
        rw [blockedRegOfThreadU_eq, blockedRegOfThreadU_eq]
        simp [GhostMtState.threads_setThread, hne]
      have hpre_b : blockedRegOfThreadU (Extra := Extra) ms (m + 1) =
          ownMtFrag (atTid (m + 1) (fragRegs (machineRegsOfThread ts))) := by
        rw [blockedRegOfThreadU_eq]
        have hbeq : (ExecStatus.Running == ExecStatus.Running) = true := rfl
        simp [hts, hrun, hfw, hbeq]
      have hpost_b : blockedRegOfThreadU (Extra := Extra) (ms.setThread (m + 1) ts') (m + 1) = iprop(emp) := by
        rw [blockedRegOfThreadU_eq]
        simp [GhostMtState.threads_setThread, hfw']
      rw [hpool_eq, hpre_b, hpost_b]
      exact Iris.BI.sep_mono Iris.BI.sep_emp.mpr .rfl
    · have hne : m + 1 ≠ tid := heq
      have hbr_eq : blockedRegOfThreadU (Extra := Extra) (ms.setThread tid ts') (m + 1) =
          blockedRegOfThreadU ms (m + 1) := by
        rw [blockedRegOfThreadU_eq, blockedRegOfThreadU_eq]
        simp [GhostMtState.threads_setThread, hne]
      rw [hbr_eq]
      have hle' : tid ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle (Ne.symm hne))
      refine (Iris.BI.sep_mono (ih hle') .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans
        ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)

private theorem mtStep_tid_infoR {prog : Arm64.Program} {ms : GhostMtState} {os : Tid} {ms'_raw : MtState}
    (hwf : MtStateWfU ms) (hstep : MtStep prog ms.ms os ms'_raw) :
    ms.shared.groupExit = none ∧
    ∃ tid ts,
      1 ≤ tid ∧ tid ≤ ms.nextTid - 1 ∧
      ms.lthreads tid = some (os, ts) ∧
      ms.threads tid = some ts ∧
      liveOsTid ms tid = some os ∧
      ts.status = .Running := by
  have hcore : ms.shared.groupExit = none ∧ ∃ ts, ms.ms.threads os = some ts ∧ ts.status = .Running := by
    cases hstep with
    | exec hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | exec_svc hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | exec_svc_movprfx hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | halt_unmapped hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | deliver_sig _ hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | exec_rt_sigreturn_trampoline _ hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | futex_signal_wake _ hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | futex_spurious_wake hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
    | futex_deadlock_stutter hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
  rcases hcore with ⟨hge, ts, hts_os, hrun⟩
  have hc : GhostMtState.Coupled ms := mtStateWfU_coupled hwf
  obtain ⟨tid, hl⟩ := hc.2.2.2 os ts hts_os hrun
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hlive : liveOsTid ms tid = some os := liveOsTid_of_lthreads hl hrun
  obtain ⟨hlo, hhi⟩ := mtStateWfU_tid_bounds hwf hts
  have h1 : 1 ≤ tid := by unfold mainTid at hlo; exact hlo
  exact ⟨hge, tid, ts, h1, Nat.le_sub_one_of_lt hhi, hl, hts, hlive, hrun⟩

private theorem threadNextU_of_invalidateExclMon {ms ms' : GhostMtState} {t : Tid}
    (hge : ms.shared.groupExit = none) (hge' : ms'.shared.groupExit = none)
    (hth : ms'.threads t = ms.threads t ∨
      ∃ m1 m2, ms'.threads t = (ms.threads t).map (ThreadState.invalidateExclMonIfChanged m1 m2)) :
    threadNextU ms' t = threadNextU ms t := by
  rw [threadNextU_eq, threadNextU_eq, hge, hge']
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases hth with h | ⟨m1, m2, h⟩
  · rw [h]
  · rw [h]
    cases ms.threads t with
    | none => rfl
    | some ts => rfl

private theorem machineRegsOfThread_write_x0_wakeR (ts : ThreadState) (sve' : SveState) :
    machineRegsOfThread { ts with
        regs := ts.regs.write 0#5 0#64
        pc := ts.pc + 4#64
        futexWait := none
        exclMon := none
        sve := sve' } =
      { machineRegsOfThread ts with x0 := 0#64 } := by
  unfold machineRegsOfThread MachineRegs.ofState MtState.toThreadSingle
  simp [RegFile.read, RegFile.write]

private theorem ghostMtStepRel_other_threadContRef {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {ms ms' : GhostMtState} {tid t : Tid}
    (hwf : MtStateWfU ms)
    (hge : ms.shared.groupExit = none)
    (hge' : ms'.shared.groupExit = none)
    (hstepRel : GhostMtStepRel ms ms' tid)
    (hne : t ≠ tid) (hle : t ≤ ms.nextTid - 1) :
    iprop(threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) ms t ⊤ ∗
          wokenRegOfThreadU ms ms' tid t) ⊢
      threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms' t ⊤ := by
  have hlt : t < ms.nextTid :=
    Nat.lt_of_le_of_lt hle (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hwf.1) (by decide : 0 < 1))
  rcases hstepRel.2 t hne hlt with hsame | hexcl | ⟨wts, sve', hwts, hwrun, hwfw, hts'_eq⟩ | ⟨wts, uaddr2, hwts, hwrun, hwfw, hts'_eq⟩
  · unfold threadContRef
    rw [threadNextU_of_invalidateExclMon hge hge' (Or.inl hsame)]
    exact Iris.BI.sep_elim_left
  · unfold threadContRef
    rw [threadNextU_of_invalidateExclMon hge hge' (Or.inr hexcl)]
    exact Iris.BI.sep_elim_left
  · obtain ⟨uaddr, huaddr⟩ := Option.isSome_iff_exists.mp hwfw
    have hbeq : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    have htn_pre : threadNextU ms t = .blocked wts.pc (machineRegsOfThread wts) := by
      rw [threadNextU_eq]
      simp [hge, hwts, hwrun, huaddr, hbeq]
    have htn_post : threadNextU ms' t = .runnable (wts.pc + 4#64) := by
      rw [threadNextU_eq]
      simp [hge', hts'_eq, hwrun, hbeq]
    have hwreg : wokenRegOfThreadU (Extra := Extra) ms ms' tid t =
        ownMtFrag (atTid t (fragRegs { machineRegsOfThread wts with x0 := 0#64 })) := by
      rw [wokenRegOfThreadU_eq]
      simp only [hne, ↓reduceIte, hwts, hts'_eq]
      have hrw_w := machineRegsOfThread_write_x0_wakeR wts sve'
      rw [hrw_w]
      simp only [hwrun, huaddr, hbeq, Option.isSome_some, Option.isNone_none, Bool.and_true]
      rfl
    unfold threadContRef
    rw [htn_pre, htn_post, hwreg]
    unfold threadContRefOf
    exact (Iris.BI.sep_mono Iris.BI.and_elim_l .rfl).trans (Iris.BI.wand_elim .rfl)
  · obtain ⟨uaddr, huaddr⟩ := Option.isSome_iff_exists.mp hwfw
    have htn : threadNextU ms' t = threadNextU ms t := by
      rw [threadNextU_eq, threadNextU_eq]
      simp only [hge, hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hwts, hts'_eq, hwrun, huaddr]
      rfl
    unfold threadContRef
    rw [htn]
    exact Iris.BI.sep_elim_left

private theorem later_strip_holds_for {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) (n + 1)}
    (h : iprop(▷ P ∗ Q) (n + 1) x) :
    iprop(P ∗ Q) n ⟨x.val, ORA.validN_of_le (Nat.le_succ n) x.property⟩ := by
  rcases h with ⟨a, b, hord, hP, hQ⟩
  exact ⟨a, b, ORA.ordN_of_ordN_succ hord,
    hP n (Nat.lt_succ_self n),
    Q.mono hQ (ORA.ordN_refl _) (Nat.le_succ n)⟩

private theorem processTerminatedOutcome_det {ms : MtState} {out1 out2 : ProcessOutcome}
    (h1 : ProcessTerminatedOutcome ms out1) (h2 : ProcessTerminatedOutcome ms out2) :
    out1 = out2 := by
  rcases h1 with ⟨c1, hs1, ho1⟩ | ⟨s1, hs1, ho1⟩
  · rcases h2 with ⟨c2, hs2, ho2⟩ | ⟨s2, hs2, ho2⟩
    · rw [hs1] at hs2; cases hs2; rw [ho1, ho2]
    · rw [hs1] at hs2; cases hs2
  · rcases h2 with ⟨c2, hs2, ho2⟩ | ⟨s2, hs2, ho2⟩
    · rw [hs1] at hs2; cases hs2
    · rw [hs1] at hs2; cases hs2; rw [ho1, ho2]

/-- Global semantic invariant extracted from `wpRef`: holds at every finite step index `n`
    for fixed `(msB_raw, msA, k)` via an existentially chosen coupled `GhostMtState`. -/
private def RefIrisInv {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) (msB_raw msA : MtState) (k : Nat) : Prop :=
  ∀ n : Nat, ∃ (msB : GhostMtState) (k_lc : Nat), msB.ms = msB_raw ∧
    ∃ r : ValidAt (IResUR (MtGF Extra)) (n + k_lc + 2),
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
            threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) (n + k_lc + 2) r

private theorem refIrisInv_extract_pure_at {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {msB : GhostMtState} {msA : MtState} {k m k_lc : Nat}
    {r : ValidAt (IResUR (MtGF Extra)) m}
    (hr : iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
          (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
          threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) m r) :
    MtStateWfU msB ∧
    obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace ∧
    RefRunningOrSim prog obs msB.ms msA ∧
    RefDeadlockSim prog msB.ms msA := by
  have he :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
            threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) ⊢
        ⌜MtStateWfU msB ∧
         obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace ∧
         RefRunningOrSim prog obs msB.ms msA ∧
         RefDeadlockSim prog msB.ms msA⌝ := by
    refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
      (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans (Iris.BI.exists_elim fun tr => ?_))))
    unfold MtRefStateInterpAt
    rw [mtStateInterpStop_eq]
    have hwf :
        iprop((ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
               ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
               (if msB.shared.groupExit.isNone then blockedRegsPoolU msB (msB.nextTid - 1) else iprop(emp)) ∗
               (if msB.shared.groupExit.isNone then ownExclMonAuth msB else iprop(emp))) ∗
              ownSpecStateAuth msA k ∗
              ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
              ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢ ⌜MtStateWfU msB⌝ :=
      Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))
    have hrun :
        iprop((ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
               ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
               (if msB.shared.groupExit.isNone then blockedRegsPoolU msB (msB.nextTid - 1) else iprop(emp)) ∗
               (if msB.shared.groupExit.isNone then ownExclMonAuth msB else iprop(emp))) ∗
              ownSpecStateAuth msA k ∗
              ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
              ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢ ⌜RefRunningOrSim prog obs msB.ms msA⌝ :=
      Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))))
    have htr :
        iprop((ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
               ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
               (if msB.shared.groupExit.isNone then blockedRegsPoolU msB (msB.nextTid - 1) else iprop(emp)) ∗
               (if msB.shared.groupExit.isNone then ownExclMonAuth msB else iprop(emp))) ∗
              ownSpecStateAuth msA k ∗
              ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
              ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢
          ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ :=
      Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)
    have hdl :
        iprop((ownMtStateAuth (Extra := Extra) msB ∗ ownSpawnAuth (mtIsMultiThreaded msB) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU msB⌝ ∗
               ⌜RefRunningOrSim prog obs msB.ms msA⌝ ∗
               (if msB.shared.groupExit.isNone then blockedRegsPoolU msB (msB.nextTid - 1) else iprop(emp)) ∗
               (if msB.shared.groupExit.isNone then ownExclMonAuth msB else iprop(emp))) ∗
              ownSpecStateAuth msA k ∗
              ⌜obs.projectTrace msB.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace⌝ ∗
              ⌜RefDeadlockSim prog msB.ms msA⌝) ⊢ ⌜RefDeadlockSim prog msB.ms msA⌝ :=
      Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)
    have hc1 := (Iris.BI.and_intro hrun hdl).trans Iris.BI.pure_and.mp
    have hc2 := (Iris.BI.and_intro htr hc1).trans Iris.BI.pure_and.mp
    exact (Iris.BI.and_intro hwf hc2).trans Iris.BI.pure_and.mp
  exact he m r hr

private theorem refIrisInv_extract_pure {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {msB_raw msA : MtState} {k : Nat}
    (hrel : RefIrisInv (Extra := Extra) prog obs stepSpec msB_raw msA k) :
    obs.projectTrace msB_raw.toLinuxOsState.trace = obs.projectTrace msA.toLinuxOsState.trace ∧
    RefRunningOrSim prog obs msB_raw msA ∧
    RefDeadlockSim prog msB_raw msA := by
  obtain ⟨msB, _, hmsB, _, hr⟩ := hrel 0
  subst hmsB
  exact (refIrisInv_extract_pure_at hr).2

private theorem refIrisInv_extract_sig {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {msB_raw msA : MtState} {k : Nat}
    (hrel : RefIrisInv (Extra := Extra) prog obs stepSpec msB_raw msA k) :
    ∃ msB : GhostMtState, msB.ms = msB_raw ∧ MtStateWfU msB ∧ MtSigStateInv msB := by
  obtain ⟨msB, k_lc, hmsB, r, hr⟩ := hrel 0
  have hwf := (refIrisInv_extract_pure_at hr).1
  have hsig : MtSigStateInv msB := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
              threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) ⊢
          ⌜MtSigStateInv msB⌝ := by
      refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans (Iris.BI.exists_elim fun tr => ?_))))
      unfold MtRefStateInterpAt
      rw [mtStateInterpStop_eq]
      exact Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans
        ((ownMtStateAuth_valid msB).trans (Iris.BI.pure_mono fun h => h.2)))
    exact he (0 + k_lc + 2) r hr
  exact ⟨msB, hmsB, hwf, hsig⟩

private theorem refIrisInv_not_wrong {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {msB_raw msA : MtState} {k : Nat}
    (hrel : RefIrisInv (Extra := Extra) prog obs stepSpec msB_raw msA k) :
    ¬ IsWrongMachineState arm64Machine prog msB_raw := by
  obtain ⟨msB, k_lc, hmsB, r, hr⟩ := hrel 0
  subst hmsB
  obtain ⟨hwf, _, hstat, _⟩ := refIrisInv_extract_pure_at hr
  have hnot_bad : msB.ms.procStatus ≠ .Halted ∧ msB.ms.procStatus ≠ .Panicked ∧
      ∀ msg, msB.ms.procStatus ≠ .Exception msg := by
    rcases hstat with hrun | ⟨outB, hterm, _⟩ | ⟨hoom, _⟩
    · refine ⟨(fun h => by rw [hrun] at h; cases h), (fun h => by rw [hrun] at h; cases h),
        (fun _ h => by rw [hrun] at h; cases h)⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩
      · change msB.ms.procStatus = _ at hst
        refine ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ h => by rw [hst] at h; cases h)⟩
      · change msB.ms.procStatus = _ at hst
        refine ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ h => by rw [hst] at h; cases h)⟩
    · refine ⟨(fun h => by rw [hoom] at h; cases h), (fun h => by rw [hoom] at h; cases h),
        (fun _ h => by rw [hoom] at h; cases h)⟩
  rintro (hh | hp | ⟨msg, he⟩ | ⟨hrun, hnostep⟩)
  · exact hnot_bad.1 hh
  · exact hnot_bad.2.1 hp
  · exact hnot_bad.2.2 msg he
  · have hge : msB.shared.groupExit = none := (mtStateWfU_procStatus_running_iff hwf).mp hrun
    obtain ⟨ts, hts, hrun_m⟩ := hwf.2.2.2.2.2.2.1 hge
    cases hfw : ts.futexWait with
    | some uaddr =>
      obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff msB mainTid ts).mp hts
      have hos_main : os = mainTid := ((mtStateWfU_coupled hwf).1 mainTid os ts hl).mp rfl
      subst hos_main
      have hts_os : msB.ms.threads mainTid = some ts :=
        ((mtStateWfU_coupled hwf).2.1 mainTid mainTid ts hl hrun_m).2.2
      exact hnostep ⟨_, mainTid, MtStep.futex_spurious_wake (sve' := { ts.sve with pendingMovprfx := none }) hge hts_os hrun_m hfw rfl rfl⟩
    | none =>
      have h1 : 1 ≤ mainTid := by unfold mainTid; exact Nat.le_refl 1
      have hle : mainTid ≤ msB.nextTid - 1 := by
        unfold mainTid
        exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hwf.1)
      have htc : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) msB mainTid ⊤ =
          wpRef prog obs stepSpec mainTid ⊤ ts.pc := by
        unfold threadContRef
        rw [threadNextU_eq]
        have hbeq : (ExecStatus.Running == ExecStatus.Running) = true := rfl
        simp [hge, hts, hrun_m, hfw, hbeq, threadContRefOf]
      have hguard : ∀ ts', msB.threads mainTid = some ts' → ts'.status = .Running →
          ts'.pc = ts.pc ∧ ts'.futexWait = none := by
        intro ts' hts' _; rw [hts] at hts'; cases hts'; exact ⟨rfl, hfw⟩
      have hprog_fupd :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
                (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
                threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
                |={⊤, ∅}=> (⌜ThreadCanStepOrDoneU prog msB mainTid⌝ : MtIPropFor Extra)) := by
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
        refine (Iris.BI.sep_mono .rfl (threadPoolWpRef_split h1 hle).1).trans ?_
        rw [htc]
        have hdrop :
            iprop((∃ tr : List Arm64.Effect, MtRefStateInterpAt (Extra := Extra) prog obs msB msA k tr) ∗
                  (wpRef prog obs stepSpec mainTid ⊤ ts.pc ∗
                   threadPoolWpRefSkip prog obs stepSpec msB mainTid (msB.nextTid - 1))) ⊢
            iprop(∃ tr : List Arm64.Effect,
              wpRef prog obs stepSpec mainTid ⊤ ts.pc ∗ MtRefStateInterpAt prog obs msB msA k tr) := by
          refine (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans ?_
          refine Iris.BI.sep_comm.mp.trans ?_
          have hex : ∀ (A : MtIPropFor Extra) (Φ : List Arm64.Effect → MtIPropFor Extra),
              iprop(A ∗ ∃ tr, Φ tr) ⊢ iprop(∃ tr, A ∗ Φ tr) := fun A Φ =>
            Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono
              (Iris.BI.exists_elim fun tr => Iris.BI.wand_intro
                (Iris.BI.sep_comm.mp.trans (Iris.BI.exists_intro (Ψ := fun tr => iprop(A ∗ Φ tr)) tr))) .rfl).trans
              (Iris.BI.wand_elim .rfl))
          exact hex _ _
        refine hdrop.trans (Iris.BI.exists_elim fun tr => ?_)
        conv => lhs; rw [wpRef_unfold]
        unfold wpRefPre wpOneStepRef
        refine (Iris.BI.sep_mono ((Iris.BI.forall_elim msB).trans ((Iris.BI.forall_elim msA).trans
          ((Iris.BI.forall_elim k).trans (Iris.BI.forall_elim tr)))) .rfl).trans ?_
        refine (Iris.BI.wand_elim .rfl).trans ?_
        refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans ?_
        exact (Iris.BI.wand_elim .rfl).trans (fupd_mono Iris.BI.sep_elim_left)
      have hcan : ThreadCanStepOrDoneU prog msB mainTid :=
        fupd_elim_holds_pure_lc (k := k_lc) (m := 0 + k_lc + 2) (by omega)
          (hprog_fupd (0 + k_lc + 2) r hr)
      rw [threadCanStepOrDoneU_eq] at hcan
      rcases hcan with hsome | hnotrun | ⟨os, msB', _, hstep⟩
      · simp [hge] at hsome
      · simp [hts] at hnotrun
        unfold ThreadState.isRunnable at hnotrun
        rw [hrun_m, hfw] at hnotrun
        exact absurd hnotrun (by decide)
      · exact hnostep ⟨msB', os, hstep⟩

private theorem refIrisInv_runnable_step_at {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {msB_raw msB'_raw msA : MtState} {os : Tid} {ts : ThreadState} {k n' : Nat}
    (hts_os : msB_raw.threads os = some ts) (hrun : ts.status = .Running) (hfw : ts.futexWait = none)
    (hstep : MtStep prog msB_raw os msB'_raw)
    (hrel : RefIrisInv (Extra := Extra) prog obs stepSpec msB_raw msA k) :
    let p := stepSpec msB_raw os msB'_raw msA k
    (MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)) ∧
    ∃ (msB' : GhostMtState) (k_lc' : Nat), msB'.ms = msB'_raw ∧
      ∃ z : ValidAt (IResUR (MtGF Extra)) (n' + k_lc' + 2),
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc' ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
              threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) (n' + k_lc' + 2) z := by
  obtain ⟨msB, k_lc, hmsB, r, hr⟩ := hrel (n' + 2)
  subst hmsB
  obtain ⟨hwf, _, _, _⟩ := refIrisInv_extract_pure_at hr
  obtain ⟨hge, tid, ts0, h1, hle, hl, hts, hlive, hrun0⟩ := mtStep_tid_infoR hwf hstep
  have hts_eq : ts0 = ts := by
    have h := ((mtStateWfU_coupled hwf).2.1 tid os ts0 hl hrun0).2.2
    rw [hts_os] at h
    exact Option.some.inj h.symm
  subst ts0
  let R := threadPoolWpRefSkip (Extra := Extra) prog obs stepSpec msB tid (msB.nextTid - 1)
  let p := stepSpec msB.ms os msB'_raw msA k
  have htc : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) msB tid ⊤ =
      wpRef prog obs stepSpec tid ⊤ ts.pc := by
    unfold threadContRef
    rw [threadNextU_eq]
    have hbeq : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    simp [hge, hts, hrun, hfw, hbeq, threadContRefOf]
  have hguard : ∀ ts', msB.threads tid = some ts' → ts'.status = .Running →
      ts'.pc = ts.pc ∧ ts'.futexWait = none := by
    intro ts' hts' _; rw [hts] at hts'; cases hts'; exact ⟨rfl, hfw⟩
  have hprep :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
            threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
            (|={⊤, ∅}=> (∃ tr : List Arm64.Effect,
              ▷ (£ 1 -∗
                |={∅, ⊤}=> (
                  ∃ msB' : GhostMtState,
                    ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                    ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                    MtRefStateInterpAt prog obs msB' p.1 p.2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                    threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                    (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                     else iprop(emp)))))) ∗ R) := by
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
    refine (Iris.BI.sep_mono .rfl (threadPoolWpRef_split h1 hle).1).trans ?_
    rw [htc]
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_comm.mp.trans ?_
    have hex : ∀ (A : MtIPropFor Extra) (Φ : List Arm64.Effect → MtIPropFor Extra),
        iprop(A ∗ ∃ tr, Φ tr) ⊢ iprop(∃ tr, A ∗ Φ tr) := fun A Φ =>
      Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono
        (Iris.BI.exists_elim fun tr => Iris.BI.wand_intro
          (Iris.BI.sep_comm.mp.trans (Iris.BI.exists_intro (Ψ := fun tr => iprop(A ∗ Φ tr)) tr))) .rfl).trans
        (Iris.BI.wand_elim .rfl))
    refine (hex _ _).trans (Iris.BI.exists_elim fun tr => ?_)
    conv => lhs; rw [wpRef_unfold]
    unfold wpRefPre wpOneStepRef
    refine (Iris.BI.sep_mono ((Iris.BI.forall_elim msB).trans ((Iris.BI.forall_elim msA).trans
      ((Iris.BI.forall_elim k).trans (Iris.BI.forall_elim tr)))) .rfl).trans ?_
    refine (Iris.BI.wand_elim .rfl).trans ?_
    refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans ?_
    refine (Iris.BI.wand_elim .rfl).trans (fupd_mono ?_)
    refine Iris.BI.sep_elim_right.trans ((Iris.BI.forall_elim os).trans ((Iris.BI.forall_elim msB'_raw).trans ?_))
    refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro (And.intro hlive hstep)))).trans ?_
    exact (Iris.BI.wand_elim .rfl).trans (Iris.BI.exists_intro (Ψ := fun tr =>
      iprop(▷ (£ 1 -∗ |={∅, ⊤}=> (
        ∃ msB' : GhostMtState,
          ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
          ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
          MtRefStateInterpAt prog obs msB' p.1 p.2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
          threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
          wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
          (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
           else iprop(emp)))))) tr)
  have hm0 : k_lc + 1 ≤ (n' + 2) + k_lc + 2 := by omega
  obtain ⟨k1, hk1_le, y1_raw, hy1_raw⟩ := fupd_elim_holds_lc_frame hm0 (hprep _ r hr)
  have hm1_eq : (n' + 2) + k_lc + 2 - (k_lc - k1) = (n' + k1 + 3) + 1 := by omega
  have ⟨y1, hy1⟩ : ∃ y : ValidAt (IResUR (MtGF Extra)) ((n' + k1 + 3) + 1),
      iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth k1 ∗
            (∃ tr : List Arm64.Effect,
              ▷ (£ 1 -∗ |={∅, ⊤}=> (
                ∃ msB' : GhostMtState,
                  ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  MtRefStateInterpAt prog obs msB' p.1 p.2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                  threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                  wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                  (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                   else iprop(emp))))) ∗ R) ((n' + k1 + 3) + 1) y :=
    hm1_eq ▸ ⟨y1_raw, hy1_raw⟩
  -- Pull `∃ tr` out and strip `▷`
  have hpull_later :
      iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth k1 ∗
            (∃ tr : List Arm64.Effect,
              ▷ (£ 1 -∗ |={∅, ⊤}=> (
                ∃ msB' : GhostMtState,
                  ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  MtRefStateInterpAt prog obs msB' p.1 p.2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                  threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                  wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                  (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                   else iprop(emp))))) ∗ R) ⊢
      iprop((▷ (∃ tr : List Arm64.Effect,
              £ 1 -∗ |={∅, ⊤}=> (
                ∃ msB' : GhostMtState,
                  ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  MtRefStateInterpAt prog obs msB' p.1 p.2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                  threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                  wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                  (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                   else iprop(emp))))) ∗
            (wsat ∗ ownE ∅ ∗ ownLcAuth k1 ∗ R)) := by
    have hlat_ex : ∀ (Φ : List Arm64.Effect → MtIPropFor Extra),
        iprop(∃ tr, ▷ Φ tr) ⊢ iprop(▷ (∃ tr, Φ tr)) := fun Φ =>
      Iris.BI.exists_elim fun tr => Iris.BI.later_mono (Iris.BI.exists_intro tr)
    have hsh : ∀ A B C D F : MtIPropFor Extra,
        iprop(A ∗ B ∗ C ∗ D ∗ F) ⊢ iprop(D ∗ A ∗ B ∗ C ∗ F) := fun A B C D F => by
      calc iprop(A ∗ B ∗ C ∗ D ∗ F)
          ⊢ iprop((A ∗ B ∗ C) ∗ (D ∗ F)) :=
            (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
        _ ⊢ iprop((D ∗ F) ∗ (A ∗ B ∗ C)) := Iris.BI.sep_comm.mp
        _ ⊢ iprop(D ∗ (F ∗ (A ∗ B ∗ C))) := Iris.BI.sep_assoc.mp
        _ ⊢ iprop(D ∗ ((A ∗ B ∗ C) ∗ F)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
        _ ⊢ iprop(D ∗ A ∗ B ∗ C ∗ F) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono (hlat_ex _) .rfl)))).trans (hsh _ _ _ _ _)
  have hy1_strip := later_strip_holds_for (hpull_later _ y1 hy1)
  -- Mint `£ 1` via `ownLc_alloc k1 1` and feed it to the wand
  let Φpost : GhostMtState → MtIPropFor Extra := fun msB' =>
    iprop(⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
          ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
          (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
          threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
          wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
          (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
           else iprop(emp)))
  have hmint :
      iprop((∃ tr : List Arm64.Effect,
              £ 1 -∗ |={∅, ⊤}=> (
                ∃ msB' : GhostMtState,
                  ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ ∗
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  MtRefStateInterpAt prog obs msB' p.1 p.2 (tr ++ mtStepEffects prog msB.ms os msB'_raw) ∗
                  threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                  wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                  (if msB'.nextTid > msB.nextTid then threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤
                   else iprop(emp)))) ∗
            (wsat ∗ ownE ∅ ∗ ownLcAuth k1 ∗ R)) ⊢
      iprop(|==> (wsat ∗ ownE ∅ ∗ ownLcAuth (k1 + 1) ∗
            (|={∅, ⊤}=> (∃ msB' : GhostMtState, Φpost msB')) ∗ R)) := by
    have hlc := ownLc_alloc (Extra := Extra) k1 1
    have hstep1 :
        iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth k1 ∗ R) ⊢
          iprop(|==> (wsat ∗ ownE ∅ ∗ (ownLcAuth (k1 + 1) ∗ (£ 1 : MtIPropFor Extra)) ∗ R)) := by
      have h1' : iprop(ownLcAuth (Extra := Extra) k1 ∗ R) ⊢
          iprop(|==> ((ownLcAuth (k1 + 1) ∗ (£ 1 : MtIPropFor Extra)) ∗ R)) :=
        (Iris.BI.sep_mono hlc .rfl).trans Iris.BIUpdate.frame_right
      have hbL : ∀ A B : MtIPropFor Extra, iprop(A ∗ |==> B) ⊢ |==> iprop(A ∗ B) := fun A B =>
        Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h1')).trans
        ((Iris.BI.sep_mono .rfl (hbL _ _)).trans (hbL _ _))
    refine (Iris.BI.sep_mono .rfl hstep1).trans ?_
    refine (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))).trans ?_
    refine Iris.BIUpdate.mono ?_
    have hex : ∀ (Φ : List Arm64.Effect → MtIPropFor Extra) (B : MtIPropFor Extra),
        iprop((∃ tr, Φ tr) ∗ B) ⊢ iprop(∃ tr, Φ tr ∗ B) := fun Φ B =>
      (Iris.BI.sep_mono
        (Iris.BI.exists_elim fun tr => Iris.BI.wand_intro
          (Iris.BI.exists_intro (Ψ := fun tr => iprop(Φ tr ∗ B)) tr)) .rfl).trans
        (Iris.BI.wand_elim .rfl)
    refine (hex _ _).trans (Iris.BI.exists_elim fun tr => ?_)
    have hre : ∀ W A B C L R' : MtIPropFor Extra,
        iprop(W ∗ A ∗ B ∗ (C ∗ L) ∗ R') ⊢ iprop(A ∗ B ∗ C ∗ (W ∗ L) ∗ R') := fun W A B C L R' => by
      calc iprop(W ∗ A ∗ B ∗ (C ∗ L) ∗ R')
          ⊢ iprop(A ∗ W ∗ B ∗ (C ∗ L) ∗ R') :=
            Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
        _ ⊢ iprop(A ∗ B ∗ W ∗ (C ∗ L) ∗ R') :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
        _ ⊢ iprop(A ∗ B ∗ (W ∗ (C ∗ L)) ∗ R') :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)
        _ ⊢ iprop(A ∗ B ∗ (C ∗ (W ∗ L)) ∗ R') :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
              (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)) .rfl))
        _ ⊢ iprop(A ∗ B ∗ C ∗ (W ∗ L) ∗ R') :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
    refine (hre _ _ _ _ _ _).trans ?_
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))
    refine (Iris.BI.wand_elim .rfl).trans (fupd_mono ?_)
    refine Iris.BI.exists_elim fun msB' => ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono (Iris.BI.exists_intro (tr ++ mtStepEffects prog msB.ms os msB'_raw)) .rfl))).trans ?_
    exact Iris.BI.exists_intro (Ψ := Φpost) msB'
  obtain ⟨y1', hy1'⟩ := bupd_elim_holds (hmint (n' + k1 + 3) _ hy1_strip)
  have hm1' : (k1 + 1) + 1 ≤ n' + k1 + 3 := by omega
  obtain ⟨k2, hk2_le, y2_raw, hy2_raw⟩ := fupd_elim_holds_lc_frame hm1' hy1'
  have hm2_eq : n' + k1 + 3 - (k1 + 1 - k2) = n' + k2 + 2 := by omega
  have ⟨y2, hy2⟩ : ∃ y : ValidAt (IResUR (MtGF Extra)) (n' + k2 + 2),
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗
            (∃ msB' : GhostMtState, Φpost msB') ∗ R) (n' + k2 + 2) y :=
    hm2_eq ▸ ⟨y2_raw, hy2_raw⟩
  have hpull_ms :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗
            (∃ msB' : GhostMtState, Φpost msB') ∗ R) ⊢
      iprop(∃ msB' : GhostMtState, wsat ∗ ownE ⊤ ∗ ownLcAuth k2 ∗ Φpost msB' ∗ R) := by
    have hex_l : ∀ (Φ : GhostMtState → MtIPropFor Extra) (B : MtIPropFor Extra),
        iprop((∃ x, Φ x) ∗ B) ⊢ iprop(∃ x, Φ x ∗ B) := fun Φ B =>
      (Iris.BI.sep_mono (Iris.BI.exists_elim fun x => Iris.BI.wand_intro
        (Iris.BI.exists_intro (Ψ := fun x => iprop(Φ x ∗ B)) x)) .rfl).trans (Iris.BI.wand_elim .rfl)
    have hex_r : ∀ (A : MtIPropFor Extra) (Φ : GhostMtState → MtIPropFor Extra),
        iprop(A ∗ ∃ x, Φ x) ⊢ iprop(∃ x, A ∗ Φ x) := fun A Φ =>
      Iris.BI.sep_comm.mp.trans ((hex_l Φ A).trans (Iris.BI.exists_elim fun x =>
        Iris.BI.sep_comm.mp.trans (Iris.BI.exists_intro (Ψ := fun x => iprop(A ∗ Φ x)) x)))
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hex_l _ _)))).trans
      ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hex_r _ _))).trans
        ((Iris.BI.sep_mono .rfl (hex_r _ _)).trans (hex_r _ _)))
  obtain ⟨_, ⟨msB', rfl⟩, hy2'⟩ := hpull_ms (n' + k2 + 2) y2 hy2
  have hrel_post : msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗ Φpost msB' ∗ R) ⊢
          ⌜msB'.ms = msB'_raw ∧ GhostMtStepRel msB msB' tid⌝ :=
      Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)))
    exact he (n' + k2 + 2) y2 hy2'
  rcases hrel_post with ⟨hmsB'_eq, hstepRel⟩
  have hadv : MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k) := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗ Φpost msB' ∗ R) ⊢
          ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ :=
      Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))))
    exact he (n' + k2 + 2) y2 hy2'
  refine ⟨hadv, msB', k2, hmsB'_eq, y2, ?_⟩
  cases hge' : msB'.shared.groupExit with
  | some st =>
    have hfin :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗ Φpost msB' ∗ R) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k2 ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
              threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) := by
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      refine Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_left.trans ?_)))
      exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (threadPoolWpRef_of_groupExit hge' _))
    exact hfin (n' + k2 + 2) y2 hy2'
  | none =>
    have hR_step :
        iprop(R ∗ wokenRegsPoolU msB msB' tid (msB.nextTid - 1)) ⊢
          threadPoolWpRefSkip (Extra := Extra) prog obs stepSpec msB' tid (msB.nextTid - 1) :=
      threadPoolWpRefSkip_step_woken fun t _ hle_t hne_t =>
        ghostMtStepRel_other_threadContRef hwf hge hge' hstepRel hne_t hle_t
    rcases hstepRel.1 with hsame | hsucc
    · have hfin :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗ Φpost msB' ∗ R) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k2 ∗
                (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
                threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) := by
        dsimp only [Φpost]
        rw [hsame]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
        refine (Iris.BI.sep_mono (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right) .rfl).trans
          (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
        calc iprop((threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    (wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗ emp)) ∗ R)
            ⊢ iprop((threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    wokenRegsPoolU msB msB' tid (msB.nextTid - 1)) ∗ R) :=
              Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp) .rfl
          _ ⊢ iprop(threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    (R ∗ wokenRegsPoolU msB msB' tid (msB.nextTid - 1))) :=
              Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
          _ ⊢ iprop(threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    threadPoolWpRefSkip prog obs stepSpec msB' tid (msB.nextTid - 1)) :=
              Iris.BI.sep_mono .rfl hR_step
          _ ⊢ threadPoolWpRef prog obs stepSpec msB' (msB.nextTid - 1) :=
              (threadPoolWpRef_split h1 hle).2
      exact hfin (n' + k2 + 2) y2 hy2'
    · have hgt : msB'.nextTid > msB.nextTid := by rw [hsucc]; exact Nat.lt_succ_self _
      have hnt_ge1 : 1 ≤ msB.nextTid := Nat.le_trans (by decide : 1 ≤ 2) hwf.1
      have hnt_eq : (msB.nextTid - 1) + 1 = msB.nextTid := Nat.sub_add_cancel hnt_ge1
      have hnt_sub : msB'.nextTid - 1 = (msB.nextTid - 1) + 1 := by rw [hsucc, Nat.add_sub_cancel, hnt_eq]
      have hfin :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k2 ∗ Φpost msB' ∗ R) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k2 ∗
                (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
                threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) := by
        dsimp only [Φpost]
        rw [hnt_sub]
        change _ ⊢ iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k2 ∗
          (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
          (threadPoolWpRef prog obs stepSpec msB' (msB.nextTid - 1) ∗
           threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' ((msB.nextTid - 1) + 1) ⊤))
        rw [hnt_eq]
        simp only [hgt, ↓reduceIte]
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
        refine (Iris.BI.sep_mono (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right) .rfl).trans
          (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
        calc iprop((threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    (wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗
                     threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤)) ∗ R)
            ⊢ iprop(threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                    ((wokenRegsPoolU msB msB' tid (msB.nextTid - 1) ∗ R) ∗
                     threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤)) :=
              Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)))
          _ ⊢ iprop((threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ ∗
                     threadPoolWpRefSkip prog obs stepSpec msB' tid (msB.nextTid - 1)) ∗
                    threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤) :=
              (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_comm.mp.trans hR_step) .rfl)).trans Iris.BI.sep_assoc.mpr
          _ ⊢ iprop(threadPoolWpRef prog obs stepSpec msB' (msB.nextTid - 1) ∗
                    threadContRef prog obs stepSpec (wpRef prog obs stepSpec) msB' msB.nextTid ⊤) :=
              Iris.BI.sep_mono (threadPoolWpRef_split h1 hle).2 .rfl
      exact hfin (n' + k2 + 2) y2 hy2'

private theorem refIrisInv_spurious_wake_step_at {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec} {msB_raw msA : MtState} {os : Tid} {ts : ThreadState}
    {uaddr : BitVec 64} {sve' : SveState} {k n' : Nat}
    (hge : msB_raw.shared.groupExit = none)
    (hts_os : msB_raw.threads os = some ts) (hrun : ts.status = .Running)
    (hfw : ts.futexWait = some uaddr) (hsve : sve'.vlLen = ts.sve.vlLen)
    (hsve_mp : sve'.pendingMovprfx = none)
    (hrel : RefIrisInv (Extra := Extra) prog obs stepSpec msB_raw msA k) :
    let ts' : ThreadState := {
      ts with
      regs := ts.regs.write 0#5 0#64
      pc := ts.pc + 4#64
      futexWait := none
      exclMon := none
      sve := sve' }
    let msB'_raw := msB_raw.setThread os ts'
    let p := stepSpec msB_raw os msB'_raw msA k
    (MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)) ∧
    ∃ (msB' : GhostMtState) (k_lc' : Nat), msB'.ms = msB'_raw ∧
      ∃ z : ValidAt (IResUR (MtGF Extra)) (n' + k_lc' + 2),
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc' ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
              threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) (n' + k_lc' + 2) z := by
  obtain ⟨msB, k_lc, hmsB, r, hr⟩ := hrel n'
  subst hmsB
  obtain ⟨hwf, _, _, _⟩ := refIrisInv_extract_pure_at hr
  let ts' : ThreadState := {
    ts with
    regs := ts.regs.write 0#5 0#64
    pc := ts.pc + 4#64
    futexWait := none
    exclMon := none
    sve := sve' }
  have hstep : MtStep prog msB.ms os (msB.ms.setThread os ts') :=
    MtStep.futex_spurious_wake hge hts_os hrun hfw hsve hsve_mp
  obtain ⟨_, tid, ts0, h1, hle, hl, hts, hlive, hrun0⟩ := mtStep_tid_infoR hwf hstep
  have hts_eq : ts0 = ts := by
    have h := ((mtStateWfU_coupled hwf).2.1 tid os ts0 hl hrun0).2.2
    rw [hts_os] at h
    exact Option.some.inj h.symm
  subst ts0
  let msB' := msB.setThread tid ts'
  have hos_tid : msB.osTid tid = some os := GhostMtState.osTid_of_lthreads hl
  have hmsB'_eq : msB'.ms = msB.ms.setThread os ts' := by
    simp [msB', GhostMtState.setThread, hos_tid]
  have hts'_os : msB'.ms.threads os = some ts' := by
    rw [hmsB'_eq]; simp [MtState.setThread]
  let p := stepSpec msB.ms os (msB.ms.setThread os ts') msA k
  have hge' : msB'.shared.groupExit = none := hge
  have hts' : msB'.threads tid = some ts' := by simp [msB', GhostMtState.threads_setThread]
  have hwf' : MtStateWfU msB' :=
    mtStateWfU_setThread hwf hts hrun rfl
      (fun hne => hwf.2.2.2.2.1 tid ts hne hts)
      (fun _ hr => hr)
  have hrb' : machineRegsOfThread ts' = { machineRegsOfThread ts with x0 := 0#64 } :=
    machineRegsOfThread_write_x0_wakeR ts sve'
  have hR_eq : threadPoolWpRefSkip (Extra := Extra) prog obs stepSpec msB tid (msB.nextTid - 1) =
      threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1) :=
    threadPoolWpRefSkip_congr fun t _ _ hne_t =>
      (threadNextU_of_invalidateExclMon hge hge'
        (Or.inl (by simp [msB', GhostMtState.threads_setThread, hne_t]))).symm
  have hbeq : (ExecStatus.Running == ExecStatus.Running) = true := rfl
  have htn_pre : threadNextU msB tid = .blocked ts.pc (machineRegsOfThread ts) := by
    rw [threadNextU_eq]; simp [hge, hts, hrun, hfw, hbeq]
  have htn_post : threadNextU msB' tid = .runnable (ts.pc + 4#64) := by
    rw [threadNextU_eq]; simp [hge', hts', ts', hrun, hbeq]
  have hupd :
      (iprop(ownMtStateAuth (Extra := Extra) msB ∗
             ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) : MtIPropFor Extra) ⊢
        |==> iprop(ownMtStateAuth msB' ∗
                   ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))) := by
    refine (Iris.BI.and_intro (ownMtStateAuth_frag_agree msB _) .rfl).trans ?_
    refine Iris.BI.pure_elim_left fun ⟨hva, hsig, _⟩ => ?_
    have hsig' : MtSigStateInv msB' := by
      refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
      simp only [msB', GhostMtState.threads_setThread] at ht0
      by_cases ht : t = tid
      · subst ht; simp at ht0; subst ht0; exact hsig.2 t ts hts
      · simp [ht] at ht0; exact hsig.2 t ts0 ht0
    refine ownMtStateAuth_frag_update hva hsig' (fun f_frame _ _ hrel_m => ?_)
      (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
      (fun f_frame hdit t hne => by
        have hat_none : ∀ f : MachineFrag, ((atTid tid f).threads t).dit = none := by
          intro f; dsimp only [atTid]; split <;> rfl
        have heq' : ((atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }) • f_frame).threads t).dit =
            (f_frame.threads t).dit := by
          change ((atTid tid _).threads t).dit • (f_frame.threads t).dit = _; rw [hat_none]; rfl
        have heq0 : ((atTid tid (fragRegs (machineRegsOfThread ts)) • f_frame).threads t).dit =
            (f_frame.threads t).dit := by
          change ((atTid tid _).threads t).dit • (f_frame.threads t).dit = _; rw [hat_none]; rfl
        rw [heq'] at hne ⊢
        obtain ⟨ts0, hts0, hd⟩ := hdit t (by rw [heq0]; exact hne)
        rw [heq0] at hd
        by_cases ht : t = tid
        · subst ht; rw [hts] at hts0; cases hts0; exact ⟨ts', hts', hd⟩
        · exact ⟨ts0, by simp [msB', GhostMtState.threads_setThread, ht, hts0], hd⟩)
      (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
      (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
      (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
      (hhw' := fun ff _ hhw => by
        refine mtHwMonRel_conc_preserved_swap (ms := msB) (ms' := msB')
          (f := atTid tid (fragRegs (machineRegsOfThread ts)))
          (f' := atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))
          (fun t => by dsimp only [atTid, toThreadCpu, fragRegs, fragRegsCore]; split <;> rfl)
          (fun t => by dsimp only [atTid, toThreadCpu]; split <;> rfl)
          rfl rfl rfl rfl (fun t ts0 ht0 => ?_) hhw
        by_cases h : t = tid
        · subst h; rw [hts'] at ht0; cases ht0; exact Or.inl rfl
        · rw [show msB'.threads t = msB.threads t by simp [msB', GhostMtState.threads_setThread, h]] at ht0
          exact Or.inr ⟨ts0, ht0, rfl⟩)
    have hsplit := (mtMachineRelProp_threadSingle_iff hts _).mp hrel_m
    rw [mtMachineRelProp_threadSingle_iff hts' _]
    refine ⟨hsplit.1, ?_, fun t hne_t hne_f => ?_,
      by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hsplit.2.2.2.1,
      by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] using hsplit.2.2.2.2.1,
      by
        have hhw0 := hsplit.2.2.2.2.2.1
        simp only [projectTid_op, projectTid_atTid] at hhw0 ⊢
        exact hhw0,
      by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr] using hsplit.2.2.2.2.2.2⟩
    · have hproj_pre := hsplit.2.1
      simp only [projectTid_op, projectTid_atTid] at hproj_pre ⊢
      have hno_regs : (projectTid tid f_frame).regs = none := by
        have hvalid := machineRelProp_valid hproj_pre
          (by simpa [projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon] using hsplit.2.2.2.2.1)
          (by have hhw0 := hsplit.2.2.2.2.2.1; simp only [projectTid_op, projectTid_atTid] at hhw0; exact hhw0)
        cases hr : (projectTid tid f_frame).regs with
        | none => rfl
        | some x =>
          have h1v := hvalid.1
          have h2v : (fragRegs (machineRegsOfThread ts) • projectTid tid f_frame).regs =
              some (Iris.Excl.excl (DiscreteVal.mk (machineRegsOfThread ts))) • some x := by
            rw [← hr]; rfl
          rw [h2v] at h1v; exact False.elim h1v
      refine ⟨?_, hproj_pre.2.1, hproj_pre.2.2.1, hproj_pre.2.2.2.1,
              hproj_pre.2.2.2.2.1, hproj_pre.2.2.2.2.2.1, hproj_pre.2.2.2.2.2.2⟩
      have hreg_eq : (fragRegs { machineRegsOfThread ts with x0 := 0#64 } • projectTid tid f_frame).regs =
          some (Iris.Excl.excl (DiscreteVal.mk { machineRegsOfThread ts with x0 := 0#64 })) := by
        have h0 : (fragRegs { machineRegsOfThread ts with x0 := 0#64 } • projectTid tid f_frame).regs =
            ORA.op (some (Iris.Excl.excl (DiscreteVal.mk { machineRegsOfThread ts with x0 := 0#64 })))
              (projectTid tid f_frame).regs := rfl
        rw [h0, hno_regs]; rfl
      rw [hreg_eq]; exact hrb'
    · have htf_eq : (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }) • f_frame).threads t =
          f_frame.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne_t]; exact UORA.unit_left_id
      have htf_pre : (atTid tid (fragRegs (machineRegsOfThread ts)) • f_frame).threads t = f_frame.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne_t]; exact UORA.unit_left_id
      rw [htf_eq] at hne_f ⊢
      obtain ⟨ts0, hts0, htr0⟩ := hsplit.2.2.1 t hne_t (by rw [htf_pre]; exact hne_f)
      rw [htf_pre] at htr0
      exact ⟨ts0, by simp [msB', GhostMtState.threads_setThread, hne_t, hts0], htr0⟩
  have hstep_ent :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB msA k tr) ∗
            threadPoolWpRef prog obs stepSpec msB (msB.nextTid - 1)) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k_lc ∗
            |={⊤, ⊤}=> (
              ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
              threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1))) := by
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
    have hex : ∀ (Φ : List Arm64.Effect → MtIPropFor Extra) (B : MtIPropFor Extra),
        iprop((∃ tr, Φ tr) ∗ B) ⊢ iprop(∃ tr, Φ tr ∗ B) := fun Φ B =>
      (Iris.BI.sep_mono
        (Iris.BI.exists_elim fun tr => Iris.BI.wand_intro
          (Iris.BI.exists_intro (Ψ := fun tr => iprop(Φ tr ∗ B)) tr)) .rfl).trans
        (Iris.BI.wand_elim .rfl)
    refine (hex _ _).trans (Iris.BI.exists_elim fun tr => ?_)
    refine (Iris.BI.sep_mono .rfl (threadPoolWpRef_split h1 hle).1).trans ?_
    rw [hR_eq]
    have hupd_em : ownExclMonAuth (Extra := Extra) msB ⊢ |==> ownExclMonAuth msB' := by
      refine exclMon_step_ro rfl (Nat.le_refl _) fun t ts0 ht0 => ?_
      simp only [msB', GhostMtState.threads_setThread] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact Or.inl rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact Or.inr ⟨ts0, ht0, rfl⟩
    have hsi_split :
        MtRefStateInterpAt (Extra := Extra) prog obs msB msA k tr ⊢
          iprop((ownMtStateAuth msB ∗ ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) ∗
                ownSpecStateAuth msA k ∗
                ownSpawnAuth (mtIsMultiThreaded msB') ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
                ownExclMonAuth msB) := by
      unfold MtRefStateInterpAt
      rw [mtStateInterpStop_eq]
      simp only [hge, Option.isNone_none, ↓reduceIte]
      have hmt_eq : mtIsMultiThreaded msB' = mtIsMultiThreaded msB := rfl
      rw [hmt_eq]
      have hblk := blockedRegsPoolU_remove_blocked (Extra := Extra) h1 hle hts hrun hfw (ts' := ts') rfl
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_mono hblk .rfl))))))
        Iris.BI.sep_elim_left).trans ?_
      have hre : ∀ A B C D E' G F : MtIPropFor Extra,
          iprop((A ∗ B ∗ C ∗ (D ∗ E') ∗ G) ∗ F) ⊢ iprop((A ∗ E') ∗ F ∗ B ∗ C ∗ D ∗ G) := fun A B C D E' G F => by
        have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
          Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
        calc iprop((A ∗ B ∗ C ∗ (D ∗ E') ∗ G) ∗ F)
            ⊢ iprop((A ∗ B ∗ C ∗ E' ∗ D ∗ G) ∗ F) :=
              Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)))) .rfl
          _ ⊢ iprop((A ∗ E' ∗ B ∗ C ∗ D ∗ G) ∗ F) :=
              Iris.BI.sep_mono (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl (hsw C E' _)).trans (hsw B E' _))) .rfl
          _ ⊢ iprop(((A ∗ E') ∗ (B ∗ C ∗ D ∗ G)) ∗ F) :=
              Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
          _ ⊢ iprop((A ∗ E') ∗ ((B ∗ C ∗ D ∗ G) ∗ F)) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop((A ∗ E') ∗ (F ∗ (B ∗ C ∗ D ∗ G))) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
      exact hre _ _ _ _ _ _ _
    have hwand :
        threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) msB tid ⊤ ⊢
          iprop(ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                ownSpecStateAuth msA k -∗
                |={⊤, ⊤}=> (
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                  ownSpecStateAuth p.1 p.2 ∗
                  wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) := by
      unfold threadContRef
      rw [htn_pre]
      unfold threadContRefOf
      refine Iris.BI.and_elim_r.trans ((Iris.BI.forall_elim msB).trans ((Iris.BI.forall_elim os).trans
        ((Iris.BI.forall_elim (msB.ms.setThread os ts')).trans ((Iris.BI.forall_elim msA).trans (Iris.BI.forall_elim k)))) |>.trans ?_)
      exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro (And.intro hlive hstep)))).trans (Iris.BI.wand_elim .rfl)
    refine (Iris.BI.sep_mono hsi_split (Iris.BI.sep_mono hwand .rfl)).trans ?_
    have hupd_em_tail :
        iprop((ownSpecStateAuth (Extra := Extra) msA k ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
               ownExclMonAuth msB) ∗
              ((ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                ownSpecStateAuth msA k -∗
                |={⊤, ⊤}=> (
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                  ownSpecStateAuth p.1 p.2 ∗
                  wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) ∗
               threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1))) ⊢
        |==> iprop((ownSpecStateAuth msA k ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
               ownExclMonAuth msB') ∗
              ((ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                ownSpecStateAuth msA k -∗
                |={⊤, ⊤}=> (
                  ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                  ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                  ownSpecStateAuth p.1 p.2 ∗
                  wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) ∗
               threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1))) := by
      have hb_l : ∀ P Q : MtIPropFor Extra, iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) := fun _ _ =>
        Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hupd_em)))) .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hb_l _ _)))) .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hb_l _ _))) .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (hb_l _ _)) .rfl).trans ?_
      exact (Iris.BI.sep_mono (hb_l _ _) .rfl).trans Iris.BIUpdate.frame_right
    have hupd_pair :
        iprop((ownMtStateAuth (Extra := Extra) msB ∗
               ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) ∗
              ((ownSpecStateAuth msA k ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
                ownExclMonAuth msB) ∗
               ((ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                 ownSpecStateAuth msA k -∗
                 |={⊤, ⊤}=> (
                   ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                   ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                   ownSpecStateAuth p.1 p.2 ∗
                   wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) ∗
                threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1)))) ⊢
        |={⊤, ⊤}=> iprop((ownMtStateAuth (Extra := Extra) msB' ∗
               ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))) ∗
              ((ownSpecStateAuth msA k ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
                ownExclMonAuth msB') ∗
               ((ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                 ownSpecStateAuth msA k -∗
                 |={⊤, ⊤}=> (
                   ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                   ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                   ownSpecStateAuth p.1 p.2 ∗
                   wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) ∗
                threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1)))) :=
      (Iris.BI.sep_mono hupd hupd_em_tail).trans
        (((Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
          (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))))).trans
          Iris.BIUpdate.trans).trans (bupd_fupd (E := ⊤)))
    refine (Iris.BI.sep_assoc.mp.trans (hupd_pair.trans (fupd_mono ?_))).trans fupd_trans
    have happly :
        iprop((ownMtStateAuth (Extra := Extra) msB' ∗
               ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))) ∗
              ((ownSpecStateAuth msA k ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
                ownExclMonAuth msB') ∗
               ((ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                 ownSpecStateAuth msA k -∗
                 |={⊤, ⊤}=> (
                   ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                   ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                   ownSpecStateAuth p.1 p.2 ∗
                   wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) ∗
                threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1)))) ⊢
        iprop((|={⊤, ⊤}=> (
                ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
                ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
                ownSpecStateAuth p.1 p.2 ∗
                wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64))) ∗
              (ownMtStateAuth msB' ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
               ownExclMonAuth msB') ∗
              threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1)) := by
      have hre : ∀ A1 R1 S1 Rest W1 Skip1 : MtIPropFor Extra,
          iprop((A1 ∗ R1) ∗ ((S1 ∗ Rest) ∗ (W1 ∗ Skip1))) ⊢
          iprop(((W1 ∗ R1) ∗ S1) ∗ (A1 ∗ Rest) ∗ Skip1) := fun A1 R1 S1 Rest W1 Skip1 => by
        calc iprop((A1 ∗ R1) ∗ ((S1 ∗ Rest) ∗ (W1 ∗ Skip1)))
            ⊢ iprop((R1 ∗ A1) ∗ (((W1 ∗ S1) ∗ Rest) ∗ Skip1)) :=
              Iris.BI.sep_mono Iris.BI.sep_comm.mp
                (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono
                  (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mpr)) .rfl))
          _ ⊢ iprop(R1 ∗ (A1 ∗ (((W1 ∗ S1) ∗ Rest) ∗ Skip1))) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop(R1 ∗ (((W1 ∗ S1) ∗ (A1 ∗ Rest)) ∗ Skip1)) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono
                (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans
                  (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))) .rfl))
          _ ⊢ iprop(((R1 ∗ (W1 ∗ S1)) ∗ (A1 ∗ Rest)) ∗ Skip1) :=
              Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl)
          _ ⊢ iprop(((W1 ∗ R1) ∗ S1) ∗ (A1 ∗ Rest) ∗ Skip1) :=
              Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono
                (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)) .rfl)
      refine (hre _ _ _ _ _ _).trans (Iris.BI.sep_mono ?_ .rfl)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine happly.trans (fupd_frame_r.trans (fupd_mono ?_))
    have hre2 :
        iprop((⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
               ⌜obs.projectTrace (msB.ms.setThread os ts').toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace⌝ ∗
               ownSpecStateAuth (Extra := Extra) p.1 p.2 ∗
               wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64)) ∗
              (ownMtStateAuth msB' ∗ ownSpawnAuth (mtIsMultiThreaded msB') ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU msB' (msB'.nextTid - 1) ∗
               ownExclMonAuth msB') ∗
              threadPoolWpRefSkip prog obs stepSpec msB' tid (msB'.nextTid - 1)) ⊢
        iprop(⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
              (∃ tr0 : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr0) ∗
              threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) := by
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.sep_assoc.mp.trans (mtU_sep_pure_elim_l fun htr' => ?_)
      have hre3 : ∀ S W M Sk : MtIPropFor Extra,
          iprop((S ∗ W) ∗ M ∗ Sk) ⊢ iprop((M ∗ S) ∗ (W ∗ Sk)) := fun S W M Sk => by
        calc iprop((S ∗ W) ∗ M ∗ Sk)
            ⊢ iprop(S ∗ (W ∗ (M ∗ Sk))) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop(S ∗ (M ∗ (W ∗ Sk))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
          _ ⊢ iprop((M ∗ S) ∗ (W ∗ Sk)) := Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
      refine (hre3 _ _ _ _).trans (Iris.BI.sep_mono ?_ ?_)
      · refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro tr)
        unfold MtRefStateInterpAt
        have hsi' := mtStateInterpStop_intro (Extra := Extra) (prog := prog)
          (stop := fun m _ => RefStopSim prog obs m p.1) (tr := tr) hwf'
          (Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge']))
        simp only [hge', Option.isNone_none, ↓reduceIte] at hsi'
        refine Iris.BI.sep_mono hsi' ?_
        have htr'' : obs.projectTrace msB'.toLinuxOsState.trace = obs.projectTrace p.1.toLinuxOsState.trace := by
          simpa [GhostMtState.toLinuxOsState, hmsB'_eq] using htr'
        exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
          (mtU_sep_pure_intro_l htr'' (Iris.BI.pure_intro (refDeadlockSim_of_runnable hts'_os hrun rfl))))
      · have htc_post : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) msB' tid ⊤ =
            wpRef prog obs stepSpec tid ⊤ (ts.pc + 4#64) := by
          unfold threadContRef; rw [htn_post]; rfl
        rw [← htc_post]
        exact (threadPoolWpRef_split h1 hle).2
    exact hre2
  have hm0 : k_lc + 1 ≤ n' + k_lc + 2 := by omega
  obtain ⟨k1, hk1_le, y1_raw, hy1_raw⟩ := fupd_elim_holds_lc hm0 (hstep_ent (n' + k_lc + 2) r hr)
  have hm1_eq : n' + k_lc + 2 - (k_lc - k1) = n' + k1 + 2 := by omega
  have ⟨y1, hy1⟩ : ∃ y : ValidAt (IResUR (MtGF Extra)) (n' + k1 + 2),
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k1 ∗
            ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
            threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) (n' + k1 + 2) y :=
    hm1_eq ▸ ⟨y1_raw, hy1_raw⟩
  have hadv : MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k) := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k1 ∗
              ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
              threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) ⊢
          ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ :=
      Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))
    exact he (n' + k1 + 2) y1 hy1
  have hdrop :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth k1 ∗
            ⌜MtStepsPlus prog msA p.1 ∨ (p.1 = msA ∧ p.2 < k)⌝ ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
            threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k1 ∗
            (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs msB' p.1 p.2 tr) ∗
            threadPoolWpRef prog obs stepSpec msB' (msB'.nextTid - 1)) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))
  exact ⟨hadv, msB', k1, hmsB'_eq, y1, hdrop (n' + k1 + 2) y1 hy1⟩

private def stutterSimOfRefIris {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) {Ev Out : Type} (obs : ProcessObserver Ev Out)
    (stepSpec : RefStepSpec) : StutterSimRel prog obs where
  rel := RefIrisInv (Extra := Extra) prog obs stepSpec
  trace_eq := fun _ _ _ hrel => (refIrisInv_extract_pure hrel).1
  not_wrong := fun _ _ _ hrel => refIrisInv_not_wrong hrel
  term_sim := fun msB msA k outB hrel htermB => by
    obtain ⟨_, hstat, _⟩ := refIrisInv_extract_pure hrel
    rcases hstat with hrun | ⟨outB', htermB', hmatch⟩ | ⟨hoom, _⟩
    · exfalso
      rcases htermB with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (change msB.procStatus = _ at hst; rw [hrun] at hst; cases hst)
    · have heq := processTerminatedOutcome_det htermB' htermB
      subst heq
      exact hmatch
    · exfalso
      rcases htermB with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (change msB.procStatus = _ at hst; rw [hoom] at hst; cases hst)
  oom_sim := fun msB msA k hrel hoomB => by
    obtain ⟨_, hstat, _⟩ := refIrisInv_extract_pure hrel
    rcases hstat with hrun | ⟨_, htermB, _⟩ | ⟨_, hmatch⟩
    · exfalso; rw [hoomB] at hrun; cases hrun
    · exfalso
      rcases htermB with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (change msB.procStatus = _ at hst; rw [hoomB] at hst; cases hst)
    · exact hmatch
  step_sim := fun msB msB' msA k hrel ⟨os, hstep⟩ => by
    obtain ⟨_, _, hdl⟩ := refIrisInv_extract_pure hrel
    have hcore : msB.shared.groupExit = none ∧ ∃ ts, msB.threads os = some ts ∧ ts.status = .Running := by
      cases hstep with
      | exec hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | exec_svc hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | exec_svc_movprfx hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | halt_unmapped hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | deliver_sig _ hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | exec_rt_sigreturn_trampoline _ hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | futex_signal_wake _ hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | futex_spurious_wake hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
      | futex_deadlock_stutter hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
    rcases hcore with ⟨hge, ts, hts, hrun⟩
    cases hfw : ts.futexWait with
    | none =>
      let p := stepSpec msB os msB' msA k
      have hadv := (refIrisInv_runnable_step_at hts hrun hfw hstep hrel (n' := 0)).1
      have hrel' : RefIrisInv (Extra := Extra) prog obs stepSpec msB' p.1 p.2 :=
        fun n' => (refIrisInv_runnable_step_at hts hrun hfw hstep hrel (n' := n')).2
      rcases hadv with hplus | ⟨hp1, hp2⟩
      · exact Or.inl ⟨p.1, p.2, hplus, hrel'⟩
      · exact Or.inr ⟨p.2, hp2, hp1 ▸ hrel'⟩
    | some uaddr =>
      obtain ⟨msBg, hmsBg, hwfB, hsigB⟩ := refIrisInv_extract_sig hrel
      have hsp : (msB' = msB ∧ ∀ t ts', msB.threads t = some ts' → ts'.isRunnable = false) ∨
          ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
            msB' = msB.setThread os { ts with
              regs := ts.regs.write 0#5 0#64
              pc := ts.pc + 4#64
              futexWait := none
              exclMon := none
              sve := sve' } := by
        cases hstep with
        | exec _ hts' _ haw _ _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at haw; cases haw
        | exec_svc _ hts' _ haw _ _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at haw; cases haw
        | exec_svc_movprfx _ hts' _ haw _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at haw; cases haw
        | halt_unmapped _ hts' _ haw _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at haw; cases haw
        | deliver_sig _ _ hts' _ haw _ _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at haw; cases haw
        | exec_rt_sigreturn_trampoline _ _ hts' _ haw _ _ _ => rw [hts] at hts'; cases hts'; rw [hfw] at haw; cases haw
        | futex_signal_wake _ _ hts' _ _ hsig' _ =>
          rw [hts] at hts'; cases hts'
          rw [← hmsBg] at hts hsig'
          rw [isDeliverableSig_eq_false_of_os hsigB hwfB hts hrun] at hsig'; cases hsig'
        | futex_deadlock_stutter _ _ _ _ hnone _ => exact Or.inl ⟨rfl, hnone⟩
        | futex_spurious_wake _ hts' _ _ hsve hsve_mp =>
          rw [hts] at hts'; cases hts'; exact Or.inr ⟨_, hsve, hsve_mp, rfl⟩
      rcases hsp with ⟨rfl, hnone⟩ | ⟨sve', hsve, hsve_mp, rfl⟩
      · exact Or.inl ⟨msA, k, hdl hge hnone ⟨os, ts, uaddr, hts, hrun, hfw⟩, hrel⟩
      · let ts' : ThreadState := {
          ts with regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64,
                  futexWait := none, exclMon := none, sve := sve' }
        let msB1 := msB.setThread os ts'
        let p := stepSpec msB os msB1 msA k
        have hadv := (refIrisInv_spurious_wake_step_at hge hts hrun hfw hsve hsve_mp hrel (n' := 0)).1
        have hrel' : RefIrisInv (Extra := Extra) prog obs stepSpec msB1 p.1 p.2 :=
          fun n' => (refIrisInv_spurious_wake_step_at hge hts hrun hfw hsve hsve_mp hrel (n' := n')).2
        rcases hadv with hplus | ⟨hp1, hp2⟩
        · exact Or.inl ⟨p.1, p.2, hplus, hrel'⟩
        · exact Or.inr ⟨p.2, hp2, hp1 ▸ hrel'⟩

/-! ### Initial Resource Allocation Polymorphic Over `{Extra : Nat → Iris.GFunctor}` -/

private def initRefRes {Extra : Nat → Iris.GFunctor}
    (ms0B : GhostMtState) (ms0A : MtState) (f0 : MtMachineFrag) (k0 rem : Nat) : IResUR (MtGF Extra) :=
  ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
    (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
     resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
   resAt (Extra := Extra) 8 LcGName (lcAuth 0)) •
  (resAt (Extra := Extra) 2 MachineGName
      ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0B)) : MtMachineUR) • (◯V f0 : MtMachineUR)) •
   (resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle (.own 1)) •
    (resAt (Extra := Extra) 10 TraceChanGName
        (traceChannelsAuth [] rem •
          (optOutActive [], optOutActive (some []), optOutActive [], memBudgetCred rem)) •
     (resAt (Extra := Extra) 13 ExclMonGName (●V (DiscreteVal.mk ms0B) : ExclMonUR) •
      resAt (Extra := Extra) 11 SpecStateGName (specStateAuth ms0A k0 • specStateFrag ms0A k0)))))

private theorem ires_op_validN_disj {Extra : Nat → Iris.GFunctor} {n : Nat}
    {a b : IResUR (MtGF Extra)}
    (ha : ✓{n} a) (hb : ✓{n} b)
    (hdisj : ∀ j k, (a j).car k = none ∨ (b j).car k = none) :
    ✓{n} (a • b) := by
  intro j k
  change ✓{n} ((a j).car k • (b j).car k)
  rcases hdisj j k with h1 | h2
  · rw [h1]
    have hvb := hb j k
    cases h : (b j).car k with
    | none => trivial
    | some v => rw [h] at hvb; exact hvb
  · rw [h2]
    have hva := ha j k
    cases h : (a j).car k with
    | none => trivial
    | some v => rw [h] at hva; exact hva

private theorem resAt_validN_ref {Extra : Nat → Iris.GFunctor} {n : Nat}
    (i : GType) (γ : GName) (x : SlotElemFor Extra i) (hx : ✓{n} x) :
    ✓{n} resAt (Extra := Extra) i γ x := by
  intro j k
  by_cases hj : j = i
  · subst hj
    simp only [resAt, ↓reduceDIte]
    by_cases hk : k = γ
    · subst hk; simp only [GenMap.singleton_map_in]; exact hx
    · simp only [GenMap.singleton_map_none hk]; trivial
  · simp only [resAt, hj, ↓reduceDIte, GenMap.empty_map_lookup]; trivial

private theorem resAt_lookup_none_of_ne {Extra : Nat → Iris.GFunctor}
    {i j : GType} (hne : j ≠ i) (γ : GName) (x : SlotElemFor Extra i) (k : GName) :
    (resAt (Extra := Extra) i γ x j).car k = none := by
  simp [resAt, hne, GenMap.empty_map_lookup]

private theorem initRefRes_validN {Extra : Nat → Iris.GFunctor}
    {ms0B : GhostMtState} {ms0A : MtState} {f0 : MtMachineFrag} {k0 rem : Nat}
    (hrel : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0B)) f0) (n : Nat) :
    ✓{n} initRefRes (Extra := Extra) ms0B ms0A f0 k0 rem := by
  have hwsat : ✓{n} (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
      (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
       resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
      resAt (Extra := Extra) 8 LcGName (lcAuth 0))) :=
    (ORA.valid_iff_validN.mp (wsat_empty_lc_valid (Extra := Extra) 0)) n
  have hmach : ✓{n} resAt (Extra := Extra) 2 MachineGName
      ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0B)) : MtMachineUR) • (◯V f0 : MtMachineUR)) :=
    resAt_validN_ref 2 MachineGName _ ((Iris.View.auth_one_op_frag_validN_iff (R := MtMachineViewRel) (n := n)).mpr hrel)
  have hspawn : ✓{n} resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle (.own 1)) :=
    resAt_validN_ref 9 SpawnGName _ ((ORA.valid_iff_validN.mp (spawnAuth_false_single_valid (dq := .own 1) Iris.DFrac.valid_own_one)) n)
  have htc_v : ✓ (traceChannelsAuth [] rem •
      (optOutActive ([] : List Arm64.Effect), optOutActive (some ([] : List Arm64.Effect)),
       optOutActive ([] : List Arm64.SyscallEvent), memBudgetCred rem)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (optOutAuth_active_valid_iff ([] : List Arm64.Effect) []).mpr rfl
    · exact (optOutAuth_active_valid_iff (some ([] : List Arm64.Effect)) (some [])).mpr rfl
    · exact (optOutAuth_active_valid_iff ([] : List Arm64.SyscallEvent) []).mpr rfl
    · exact (memBudgetAuth_cred_valid_iff 0 rem rem).mpr (Nat.le_refl rem)
  have htc : ✓{n} resAt (Extra := Extra) 10 TraceChanGName
      (traceChannelsAuth [] rem •
        (optOutActive ([] : List Arm64.Effect), optOutActive (some ([] : List Arm64.Effect)),
         optOutActive ([] : List Arm64.SyscallEvent), memBudgetCred rem)) :=
    resAt_validN_ref 10 TraceChanGName _ ((ORA.valid_iff_validN.mp htc_v) n)
  have hspec : ✓{n} resAt (Extra := Extra) 11 SpecStateGName (specStateAuth ms0A k0 • specStateFrag ms0A k0) :=
    resAt_validN_ref 11 SpecStateGName _ ((ORA.valid_iff_validN.mp (specState_valid ms0A k0)) n)
  have hexcl : ✓{n} resAt (Extra := Extra) 13 ExclMonGName (●V (DiscreteVal.mk ms0B) : ExclMonUR) :=
    resAt_validN_ref 13 ExclMonGName _
      ((Iris.View.auth_one_validN_iff (R := ExclMonViewRel) n ⟨ms0B⟩).mpr fun _ => trivial)
  have h13_11 := ires_op_validN_disj hexcl hspec fun j k => by
    by_cases h : j = 13
    · right; subst h; exact resAt_lookup_none_of_ne (by decide) _ _ k
    · left; exact resAt_lookup_none_of_ne h _ _ k
  have h10_11 := ires_op_validN_disj htc h13_11 fun j k => by
    by_cases h : j = 10
    · right; subst h
      change ((resAt (Extra := Extra) 13 _ _ 10).car k • (resAt (Extra := Extra) 11 _ _ 10).car k) = none
      rw [resAt_lookup_none_of_ne (by decide), resAt_lookup_none_of_ne (by decide)]; rfl
    · left; exact resAt_lookup_none_of_ne h _ _ k
  have h9_11 := ires_op_validN_disj hspawn h10_11 fun j k => by
    by_cases h : j = 9
    · right; subst h
      change ((resAt (Extra := Extra) 10 _ _ 9).car k •
        ((resAt (Extra := Extra) 13 _ _ 9).car k • (resAt (Extra := Extra) 11 _ _ 9).car k)) = none
      rw [resAt_lookup_none_of_ne (by decide), resAt_lookup_none_of_ne (by decide),
          resAt_lookup_none_of_ne (by decide)]; rfl
    · left; exact resAt_lookup_none_of_ne h _ _ k
  have h2_11 := ires_op_validN_disj hmach h9_11 fun j k => by
    by_cases h : j = 2
    · right; subst h
      change ((resAt (Extra := Extra) 9 _ _ 2).car k •
        ((resAt (Extra := Extra) 10 _ _ 2).car k •
         ((resAt (Extra := Extra) 13 _ _ 2).car k • (resAt (Extra := Extra) 11 _ _ 2).car k))) = none
      rw [resAt_lookup_none_of_ne (by decide), resAt_lookup_none_of_ne (by decide),
          resAt_lookup_none_of_ne (by decide), resAt_lookup_none_of_ne (by decide)]; rfl
    · left; exact resAt_lookup_none_of_ne h _ _ k
  refine ires_op_validN_disj hwsat h2_11 fun j k => ?_
  by_cases h : j = 0 ∨ j = 1 ∨ j = 8
  · right
    have hne2 : j ≠ 2 := by rcases h with rfl | rfl | rfl <;> decide
    have hne9 : j ≠ 9 := by rcases h with rfl | rfl | rfl <;> decide
    have hne10 : j ≠ 10 := by rcases h with rfl | rfl | rfl <;> decide
    have hne13 : j ≠ 13 := by rcases h with rfl | rfl | rfl <;> decide
    have hne11 : j ≠ 11 := by rcases h with rfl | rfl | rfl <;> decide
    change ((resAt (Extra := Extra) 2 _ _ j).car k •
      ((resAt (Extra := Extra) 9 _ _ j).car k •
       ((resAt (Extra := Extra) 10 _ _ j).car k •
        ((resAt (Extra := Extra) 13 _ _ j).car k • (resAt (Extra := Extra) 11 _ _ j).car k)))) = none
    rw [resAt_lookup_none_of_ne hne2, resAt_lookup_none_of_ne hne9,
        resAt_lookup_none_of_ne hne10, resAt_lookup_none_of_ne hne13,
        resAt_lookup_none_of_ne hne11]; rfl
  · left
    have h0 : j ≠ 0 := fun he => h (Or.inl he)
    have h1 : j ≠ 1 := fun he => h (Or.inr (Or.inl he))
    have h8 : j ≠ 8 := fun he => h (Or.inr (Or.inr he))
    change (((resAt (Extra := Extra) 0 _ _ j).car k •
      ((resAt (Extra := Extra) 1 _ _ j).car k • (resAt (Extra := Extra) 1 _ _ j).car k)) •
      (resAt (Extra := Extra) 8 _ _ j).car k) = none
    rw [resAt_lookup_none_of_ne h0, resAt_lookup_none_of_ne h1, resAt_lookup_none_of_ne h1,
        resAt_lookup_none_of_ne h8]; rfl

private theorem ownM_initRefRes_entails {Extra : Nat → Iris.GFunctor}
    (ms0B : GhostMtState) (ms0A : MtState) (f0 : MtMachineFrag) (k0 rem : Nat) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (initRefRes (Extra := Extra) ms0B ms0A f0 k0 rem) : MtIPropFor Extra) ⊢
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            (ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗
             (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0B) ∗ ownSpecStateAuth ms0A k0) ∗
            (singleThread (.own 1) ∗ ownMtFrag f0 ∗ ownSpecStateFrag ms0A k0 ∗
             effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem)) := by
  unfold initRefRes
  have hright :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 2 MachineGName
            ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0B)) : MtMachineUR) • (◯V f0 : MtMachineUR)) •
         (resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle (.own 1)) •
          (resAt (Extra := Extra) 10 TraceChanGName
              (traceChannelsAuth [] rem •
                (optOutActive [], optOutActive (some []), optOutActive [], memBudgetCred rem)) •
           (resAt (Extra := Extra) 13 ExclMonGName (●V (DiscreteVal.mk ms0B) : ExclMonUR) •
            resAt (Extra := Extra) 11 SpecStateGName (specStateAuth ms0A k0 • specStateFrag ms0A k0))))) :
        MtIPropFor Extra) ⊢
      iprop((ownMtStateAuth ms0B ∗ ownMtFrag f0) ∗
            (ownSpawnAuth false ∗ singleThread (.own 1)) ∗
            ((ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0B) ∗
              (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem)) ∗
            (ownSpecStateAuth ms0A k0 ∗ ownSpecStateFrag ms0A k0)) := by
    refine (UPred.ownM_op _ _).mp.trans (Iris.BI.sep_mono ?_ ((UPred.ownM_op _ _).mp.trans
      (Iris.BI.sep_mono ?_ ((UPred.ownM_op _ _).mp.trans ?_))))
    · refine (ownM_resAt_to_ownUCMRA 2 MachineGName _).trans ?_
      rw [ownUCMRA_op]; exact .rfl
    · refine (ownM_resAt_to_ownUCMRA 9 SpawnGName _).trans ?_
      rw [ownUCMRA_op]; exact .rfl
    · have htc :
          (UPred.ownM (M := IResUR (MtGF Extra))
            (resAt (Extra := Extra) 10 TraceChanGName
              (traceChannelsAuth [] rem •
                (optOutActive [], optOutActive (some []), optOutActive [], memBudgetCred rem))) :
            MtIPropFor Extra) ⊢
            iprop(ownTraceChanAuth [] rem ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem)) := by
        refine (ownM_resAt_to_ownUCMRA 10 TraceChanGName _).trans ?_
        rw [ownUCMRA_op]
        refine Iris.BI.sep_mono .rfl ?_
        change ownTraceChanRaw (Extra := Extra) _ ⊢ _
        rw [ownTraceChanRaw_quad]
        exact .rfl
      have hem_sp :
          (UPred.ownM (M := IResUR (MtGF Extra))
            (resAt (Extra := Extra) 13 ExclMonGName (●V (DiscreteVal.mk ms0B) : ExclMonUR) •
             resAt (Extra := Extra) 11 SpecStateGName (specStateAuth ms0A k0 • specStateFrag ms0A k0)) :
            MtIPropFor Extra) ⊢
            iprop(ownExclMonAuth ms0B ∗ (ownSpecStateAuth ms0A k0 ∗ ownSpecStateFrag ms0A k0)) := by
        refine (UPred.ownM_op _ _).mp.trans (Iris.BI.sep_mono ?_ ?_)
        · exact ownM_resAt_to_ownUCMRA 13 ExclMonGName _
        · refine (ownM_resAt_to_ownUCMRA 11 SpecStateGName _).trans ?_
          rw [ownUCMRA_op]; exact .rfl
      refine (Iris.BI.sep_mono htc hem_sp).trans ?_
      have hre : ∀ A B E C : MtIPropFor Extra,
          iprop((A ∗ B) ∗ (E ∗ C)) ⊢ iprop(((A ∗ E) ∗ B) ∗ C) := fun _ _ _ _ => by
        refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr
      exact hre _ _ _ _
  refine (UPred.ownM_op _ _).mp.trans ?_
  refine (Iris.BI.sep_mono (wsat_empty_with_mask_lc (Extra := Extra) 0) hright).trans ?_
  have hsh : ∀ W E L A1 F1 A2 F2 A3 F3 A4 F4 : MtIPropFor Extra,
        iprop((W ∗ E ∗ L) ∗ ((A1 ∗ F1) ∗ (A2 ∗ F2) ∗ (A3 ∗ F3) ∗ (A4 ∗ F4))) ⊢
        iprop(W ∗ E ∗ L ∗ (A1 ∗ A2 ∗ A3 ∗ A4) ∗ (F2 ∗ F1 ∗ F4 ∗ F3)) :=
      fun W E L A1 F1 A2 F2 A3 F3 A4 F4 => by
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))))
        have hpull2 : ∀ X1 Y1 X2 Y2 : MtIPropFor Extra,
            iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) ⊢ iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) := fun X1 Y1 X2 Y2 =>
          Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl
            (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
            Iris.BI.sep_assoc.mpr)
        calc iprop((A1 ∗ F1) ∗ (A2 ∗ F2) ∗ (A3 ∗ F3) ∗ (A4 ∗ F4))
            ⊢ iprop((A1 ∗ F1) ∗ (A2 ∗ F2) ∗ ((A3 ∗ A4) ∗ (F3 ∗ F4))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hpull2 _ _ _ _))
          _ ⊢ iprop((A1 ∗ F1) ∗ ((A2 ∗ A3 ∗ A4) ∗ (F2 ∗ F3 ∗ F4))) :=
              Iris.BI.sep_mono .rfl (hpull2 _ _ _ _)
          _ ⊢ iprop((A1 ∗ A2 ∗ A3 ∗ A4) ∗ (F1 ∗ F2 ∗ F3 ∗ F4)) := hpull2 _ _ _ _
          _ ⊢ iprop((A1 ∗ A2 ∗ A3 ∗ A4) ∗ (F2 ∗ F1 ∗ F4 ∗ F3)) :=
              Iris.BI.sep_mono .rfl
                ((Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)).trans
                  (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))
  exact hsh _ _ _ _ _ _ _ _ _ _ _

/-- **Iris Refinement Adequacy Theorem (`refines_adequacy`)**, polymorphic over user cameras
    `{Extra : Nat → Iris.GFunctor}`:
    From a `wpRef` proof over `MtIPropFor Extra` starting with `singleThread (.own 1)`, initial
    machine fragment `f0`, initial specification state `ownSpecStateFrag ms0A k0`, and all 4 trace
    channels, concludes full 5-case CompCert-style behavioral refinement
    `Arm64.Process.ProcessRefines prog obs (MtState.ofSingle s0B) ms0A` with zero Iris in the TCB. -/
theorem refines_adequacy {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec}
    {s0B : State} {ms0A : MtState} {f0 : MtMachineFrag} {k0 rem : Nat}
    (hrun : s0B.status = .Running)
    (hva : UserVaMapped s0B.mem)
    (hsig : SigStateInvCore s0B.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0B) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0B) f0)
    (htrace0 : obs.projectTrace (MtState.ofSingle s0B).toLinuxOsState.trace =
               obs.projectTrace ms0A.toLinuxOsState.trace)
    (hmono : OsTracePrefixMono prog)
    (hwp : iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0 ∗ ownSpecStateFrag ms0A k0 ∗
                 effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤, ⊤}=> wpRef (Extra := Extra) prog obs stepSpec mainTid ⊤ s0B.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0B.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0B.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0B) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessRefines prog obs (MtState.ofSingle s0B) ms0A := by
  let ms0B := GhostMtState.ofSingle s0B
  have hwf0 : MtStateWfU ms0B := mtStateWfU_ofSingle hrun
  have hge0 : ms0B.shared.groupExit = none := by simp [ms0B, GhostMtState.ofSingle, MtState.ofSingle, SharedState.ofSingle, hrun]
  have hts0 : ms0B.threads mainTid = some (ThreadState.ofSingle s0B) := by simp [ms0B]
  have hts0_os : ms0B.ms.threads mainTid = some (ThreadState.ofSingle s0B) := by simp [ms0B, GhostMtState.ofSingle, MtState.ofSingle]
  have hdl0 : RefDeadlockSim prog ms0B.ms ms0A :=
    refDeadlockSim_of_runnable hts0_os hrun rfl
  have hvrel : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0B)) f0 :=
    ⟨hva, (mtSigStateInv_ofSingle_iff s0B).mpr hsig, hrel, fun _ => ⟨hdisc, hdit, hmon⟩,
      (fun ht => nomatch ht), (mtFpcrInv_ofSingle_iff s0B).mpr hfpcr,
      (mtMovprfxInv_ofSingle_iff s0B).mpr hmov, hhw⟩
  have htc0 : threadContRef (Extra := Extra) prog obs stepSpec (wpRef prog obs stepSpec) ms0B mainTid ⊤ =
      wpRef prog obs stepSpec mainTid ⊤ s0B.pc := by
    unfold threadContRef
    rw [threadNextU_eq]
    have hbeq : (ExecStatus.Running == ExecStatus.Running) = true := rfl
    simp [hge0, hts0, ThreadState.ofSingle, hrun, hbeq, threadContRefOf]
  have hinit_inv : RefIrisInv (Extra := Extra) prog obs stepSpec (MtState.ofSingle s0B) ms0A k0 := by
    intro n
    let x0 : ValidAt (IResUR (MtGF Extra)) (n + 0 + 2) :=
      ⟨initRefRes (Extra := Extra) ms0B ms0A f0 k0 rem, initRefRes_validN hvrel (n + 0 + 2)⟩
    have hsi0 :
        iprop(ownMtStateAuth (Extra := Extra) ms0B ∗ ownSpawnAuth false ∗
              (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0B) ∗ ownSpecStateAuth ms0A k0) ⊢
          MtRefStateInterpAt prog obs ms0B ms0A k0 [] := by
      unfold MtRefStateInterpAt
      have hmt0 : mtIsMultiThreaded ms0B = false := by
        simp [ms0B, GhostMtState.ofSingle, mtIsMultiThreaded, GhostMtState.nextTid, mainTid]
      have hblk0 := blockedRegsPoolU_ofSingle (Extra := Extra) s0B
      have hst0 := mtStateInterpStop_intro (Extra := Extra) (prog := prog)
        (stop := fun m _ => RefStopSim prog obs m ms0A) (ms := ms0B) (tr := []) hwf0
        (Or.inl (by simp [MtState.procStatus, SharedLinuxState.procStatus, hge0]))
      simp only [hge0, Option.isNone_none, ↓reduceIte, hmt0] at hst0
      have hre :
          iprop(ownMtStateAuth (Extra := Extra) ms0B ∗ ownSpawnAuth false ∗
                (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0B) ∗ ownSpecStateAuth ms0A k0) ⊢
          iprop((ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗
                 (∃ r : Nat, ownTraceChanAuth [] r) ∗
                 blockedRegsPoolU ms0B (ms0B.nextTid - 1) ∗ ownExclMonAuth ms0B) ∗
                ownSpecStateAuth ms0A k0) := by
        calc iprop(ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0B) ∗ ownSpecStateAuth ms0A k0)
            ⊢ iprop(ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗
                    ((∃ r : Nat, ownTraceChanAuth [] r) ∗
                      (blockedRegsPoolU ms0B (ms0B.nextTid - 1) ∗ ownExclMonAuth ms0B)) ∗
                    ownSpecStateAuth ms0A k0) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
                (Iris.BI.sep_mono (Iris.BI.exists_intro rem)
                  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono hblk0 .rfl))) .rfl))
          _ ⊢ iprop((ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗
                     (∃ r : Nat, ownTraceChanAuth [] r) ∗
                     blockedRegsPoolU ms0B (ms0B.nextTid - 1) ∗ ownExclMonAuth ms0B) ∗
                    ownSpecStateAuth ms0A k0) := by
                calc iprop(ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗
                           ((∃ r : Nat, ownTraceChanAuth [] r) ∗
                             (blockedRegsPoolU ms0B (ms0B.nextTid - 1) ∗ ownExclMonAuth ms0B)) ∗
                           ownSpecStateAuth ms0A k0)
                    ⊢ iprop(ownMtStateAuth ms0B ∗
                            ((ownSpawnAuth false ∗
                              ((∃ r : Nat, ownTraceChanAuth [] r) ∗
                                (blockedRegsPoolU ms0B (ms0B.nextTid - 1) ∗ ownExclMonAuth ms0B))) ∗
                             ownSpecStateAuth ms0A k0)) :=
                      Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
                  _ ⊢ iprop((ownMtStateAuth ms0B ∗ ownSpawnAuth false ∗
                             (∃ r : Nat, ownTraceChanAuth [] r) ∗
                             blockedRegsPoolU ms0B (ms0B.nextTid - 1) ∗ ownExclMonAuth ms0B) ∗
                            ownSpecStateAuth ms0A k0) :=
                      Iris.BI.sep_assoc.mpr
      refine hre.trans (Iris.BI.sep_mono hst0 ?_)
      exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl
        (mtU_sep_pure_intro_l htrace0 (Iris.BI.pure_intro hdl0)))
    have hent :
        (UPred.ownM (M := IResUR (MtGF Extra)) (initRefRes (Extra := Extra) ms0B ms0A f0 k0 rem) : MtIPropFor Extra) ⊢
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (|={⊤, ⊤}=> wpRef prog obs stepSpec mainTid ⊤ s0B.pc) ∗
              MtRefStateInterpAt prog obs ms0B ms0A k0 []) := by
      refine (ownM_initRefRes_entails ms0B ms0A f0 k0 rem).trans ?_
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      exact (Iris.BI.sep_mono hsi0 hwp).trans Iris.BI.sep_comm.mp
    have hhold := hent (n + 0 + 2) x0 (ORA.ordN_refl _)
    obtain ⟨k1, hk1_le, y1, hy1⟩ := fupd_elim_holds_lc_frame (k := 0) (by omega) hhold
    have hk1_eq : k1 = 0 := Nat.le_zero.mp hk1_le
    subst hk1_eq
    have hfin :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              wpRef prog obs stepSpec mainTid ⊤ s0B.pc ∗
              MtRefStateInterpAt prog obs ms0B ms0A k0 []) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs ms0B ms0A k0 tr) ∗
              threadPoolWpRef prog obs stepSpec ms0B (ms0B.nextTid - 1)) := by
      change _ ⊢ iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
        (∃ tr : List Arm64.Effect, MtRefStateInterpAt prog obs ms0B ms0A k0 tr) ∗
        (iprop(emp) ∗ threadContRef prog obs stepSpec (wpRef prog obs stepSpec) ms0B mainTid ⊤))
      rw [htc0]
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono (Iris.BI.exists_intro []) Iris.BI.emp_sep.mpr)
    exact ⟨ms0B, 0, rfl, y1, hfin (n + 0 + 2) y1 hy1⟩
  exact processRefines_of_stutterSim (stutterSimOfRefIris (Extra := Extra) prog obs stepSpec) hmono ⟨k0, hinit_inv⟩

/-- **Whole-Binary ELF Refinement Adequacy (`elfRefines_adequacy`)**, polymorphic over user
    cameras `{Extra : Nat → Iris.GFunctor}`: lifts `refines_adequacy` to `Arm64.Process.ElfRefines`. -/
theorem elfRefines_adequacy {Extra : Nat → Iris.GFunctor}
    {elfB elfA : List (BitVec 8)} {imgB imgA : ElfImage}
    {pre : ProcessInputs → Prop} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {prog : Arm64.Program}
    {cpuPre : CpuProfile → Prop}
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hmono : OsTracePrefixMono prog)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0B s0A f0 k0 rem stepSpec,
        imgB.loadState inputs cpu = .ok s0B ∧
        imgA.loadState inputs cpu = .ok s0A ∧
        MtMachineRelProp (GhostMtState.ofSingle s0B) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0B) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0B) f0 ∧
        (iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0 ∗
               ownSpecStateFrag (MtState.ofSingle s0A) k0 ∗
               effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤, ⊤}=> wpRef (Extra := Extra) prog obs stepSpec mainTid ⊤ imgB.entry)) :
    Arm64.Process.ElfRefines elfB elfA pre obs prog cpuPre := by
  refine ⟨imgB, imgA, hparseB, hparseA, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨htop, hrlim, s0B, s0A, f0, k0, rem, stepSpec, hloadB, hloadA, hrel, hdisc, hdit, hmon, hhw, hwp⟩ :=
    hrun cpu hcpu inputs hpre hauxv
  obtain ⟨hrunB, hpcB, _, htrB⟩ := loadState_status_and_fs hloadB
  obtain ⟨_, _, _, htrA⟩ := loadState_status_and_fs hloadA
  rw [← hpcB] at hwp
  have htrace0 : obs.projectTrace (MtState.ofSingle s0B).toLinuxOsState.trace =
      obs.projectTrace (MtState.ofSingle s0A).toLinuxOsState.trace := by
    change obs.projectTrace s0B.os.trace = obs.projectTrace s0A.os.trace
    change s0B.os.trace = [] at htrB
    change s0A.os.trace = [] at htrA
    rw [htrB, htrA]
  exact ⟨s0B, s0A, hloadB, hloadA,
    refines_adequacy hrunB (loadState_userVaMapped htop hloadB) (loadState_sigStateInv hrlim hloadB)
      hrel hdisc hdit htrace0 hmono hwp hmon (loadState_fpcr hloadB) (loadState_pendingMovprfx hloadB) hhw⟩

/-- Initial concurrent full-state fragment for `s` at VA granularity `g` (discarded `tpidr`,
    zero `dit` fragment, matching `MtMachineRelProp` + `MtTpidrDiscardOnly` + `MtDitRel`). -/
noncomputable def fullStateFragAtRef (g : VaGranularity) (s : State) : MachineFrag :=
  { fullStateFragAtCore arm64LinuxCpuView g s with
      tpidr := some (.discard, Iris.toAgree (DiscreteVal.mk s.tpidrEl0)) }

/-- **Whole-Binary ELF Refinement Adequacy (Full-State Convenience Corollary)** at VA granularity
    `g` (default `.gib64`): automatically discharges `MtMachineRelProp`, `MtTpidrDiscardOnly`,
    `MtDitRel`, `UserVaMapped`, `SigStateInvCore`, and initial empty-trace equality from
    `imgB.loadState inputs = .ok s0B` and `imgA.loadState inputs = .ok s0A`. -/
theorem elfRefines_adequacy_fullState {Extra : Nat → Iris.GFunctor}
    (g : VaGranularity := .gib64)
    {elfB elfA : List (BitVec 8)} {imgB imgA : ElfImage}
    {pre : ProcessInputs → Prop} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {prog : Arm64.Program}
    {cpuPre : CpuProfile → Prop}
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hmono : OsTracePrefixMono prog)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0B s0A k0 rem stepSpec,
        imgB.loadState inputs cpu = .ok s0B ∧
        imgA.loadState inputs cpu = .ok s0A ∧
        (iprop(singleThread (Extra := Extra) (.own 1) ∗
               ownMtFrag (atTid mainTid (fullStateFragAtRef g s0B)) ∗
               ownSpecStateFrag (MtState.ofSingle s0A) k0 ∗
               effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤, ⊤}=> wpRef (Extra := Extra) prog obs stepSpec mainTid ⊤ imgB.entry)) :
    Arm64.Process.ElfRefines elfB elfA pre obs prog cpuPre := by
  refine elfRefines_adequacy (Extra := Extra) hparseB hparseA hmono fun cpu hcpu inputs hpre hauxv => ?_
  obtain ⟨htop, hrlim, s0B, s0A, k0, rem, stepSpec, hloadB, hloadA, hwp⟩ := hrun cpu hcpu inputs hpre hauxv
  obtain ⟨_, _, hfsB, _⟩ := loadState_status_and_fs hloadB
  have hrelS : MachineRelProp s0B (fullStateFragAtRef g s0B) := by
    rw [show MachineRelProp s0B (fullStateFragAtRef g s0B) ↔
          MachineRelPropCore arm64LinuxCpuView s0B (fullStateFragAtRef g s0B) from Iff.rfl,
        machineRelPropCore_iff_linux]
    have hbase := (machineRelPropCore_iff_linux (V := arm64LinuxCpuView) s0B
      (fullStateFragAtCore arm64LinuxCpuView g s0B)).mp
      (machineRelProp_fullStateFragAt g
        (by rw [hfsB, initFsState_fds]; rfl)
        (by rw [hfsB, initFsState_fds]; rfl)
        (by rw [hfsB, initFsState_fds]; rfl)
        (by rw [hfsB]; rfl) (by rw [hfsB]; rfl) (by rw [hfsB]; rfl)
        (by rw [hfsB]; exact initFsState_cwd inputs)
        (by rw [hfsB]; exact initFsState_umask inputs)
        (by intro a _; rw [loadState_icache hloadB]; exact Nat.le_refl 5)
        (by rw [hfsB]; exact fsOfdInv_initFsState inputs))
    exact ⟨hbase.1, ⟨trivial, rfl⟩, hbase.2.2.1, hbase.2.2.2⟩
  have hrelM : MtMachineRelProp (GhostMtState.ofSingle s0B) (atTid mainTid (fullStateFragAtRef g s0B)) :=
    (mtMachineRelProp_ofSingle_iff s0B (fullStateFragAtRef g s0B)).mpr ⟨hrelS,
      by unfold fullStateFragAtRef; rw [fullStateFragAtCore_eq_struct]; trivial,
      by unfold fullStateFragAtRef; rw [fullStateFragAtCore_eq_struct]; exact ⟨trivial, trivial, trivial, trivial⟩⟩
  have hdiscM : MtTpidrDiscardOnly (atTid mainTid (fullStateFragAtRef g s0B)) :=
    (mtTpidrDiscardOnly_atTid_iff mainTid (fullStateFragAtRef g s0B)).mpr (by
      unfold fullStateFragAtRef TpidrDiscardOnly; trivial)
  have hditM : MtDitRel (GhostMtState.ofSingle s0B) (atTid mainTid (fullStateFragAtRef g s0B)) :=
    mtDitRel_atTid (GhostMtState.ofSingle s0B) mainTid (fullStateFragAtRef g s0B)
  have hmonM : MtExclMonUnknownOnly (atTid mainTid (fullStateFragAtRef g s0B)) :=
    (mtExclMonUnknownOnly_atTid_iff mainTid (fullStateFragAtRef g s0B)).mpr (by
      unfold fullStateFragAtRef; rw [fullStateFragAtCore_eq_struct]; trivial)
  have hhwM : MtHwMonRel .conc (GhostMtState.ofSingle s0B) (atTid mainTid (fullStateFragAtRef g s0B)) := by
    refine ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr ?_,
      fun t _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
      fun t => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
      fun t ⟨_, hc⟩ => by dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩, ?_, ?_, ?_⟩
    · unfold fullStateFragAtRef; rw [fullStateFragAtCore_eq_struct]; trivial
    · intro ag hag
      change (fullStateFragAtRef g s0B).hwMon.zvaGranule = some ag at hag
      unfold fullStateFragAtRef at hag; rw [fullStateFragAtCore_eq_struct] at hag; cases hag
    · intro ag hag
      change (fullStateFragAtRef g s0B).hwMon.cacheLine = some ag at hag
      unfold fullStateFragAtRef at hag; rw [fullStateFragAtCore_eq_struct] at hag; cases hag
    · intro ag hag
      change (fullStateFragAtRef g s0B).hwMon.cpuBits = some ag at hag
      unfold fullStateFragAtRef at hag; rw [fullStateFragAtCore_eq_struct] at hag; cases hag
  exact ⟨htop, hrlim, s0B, s0A, atTid mainTid (fullStateFragAtRef g s0B), k0, rem, stepSpec,
    hloadB, hloadA, hrelM, hdiscM, hditM, hmonM, hhwM, hwp⟩

/-- Convenience specialization of `refines_adequacy` to `Program.pureMem`, discharging
    `OsTracePrefixMono Program.pureMem` automatically via `osTracePrefixMono_pureMem`. -/
theorem refines_adequacy_pureMem {Extra : Nat → Iris.GFunctor}
    {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {stepSpec : RefStepSpec}
    {s0B : State} {ms0A : MtState} {f0 : MtMachineFrag} {k0 rem : Nat}
    (hrun : s0B.status = .Running)
    (hva : UserVaMapped s0B.mem)
    (hsig : SigStateInvCore s0B.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0B) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0B) f0)
    (htrace0 : obs.projectTrace (MtState.ofSingle s0B).toLinuxOsState.trace =
               obs.projectTrace ms0A.toLinuxOsState.trace)
    (hwp : iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0 ∗ ownSpecStateFrag ms0A k0 ∗
                 effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤, ⊤}=> wpRef (Extra := Extra) Program.pureMem obs stepSpec mainTid ⊤ s0B.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0B.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0B.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0B) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessRefines Program.pureMem obs (MtState.ofSingle s0B) ms0A :=
  refines_adequacy hrun hva hsig hrel hdisc hdit htrace0 osTracePrefixMono_pureMem hwp hmon hfpcr hmov hhw

/-- Convenience specialization of `elfRefines_adequacy` to `Program.pureMem`, discharging
    `OsTracePrefixMono Program.pureMem` automatically via `osTracePrefixMono_pureMem`. -/
theorem elfRefines_adequacy_pureMem {Extra : Nat → Iris.GFunctor}
    {elfB elfA : List (BitVec 8)} {imgB imgA : ElfImage}
    {pre : ProcessInputs → Prop} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {cpuPre : CpuProfile → Prop}
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0B s0A f0 k0 rem stepSpec,
        imgB.loadState inputs cpu = .ok s0B ∧
        imgA.loadState inputs cpu = .ok s0A ∧
        MtMachineRelProp (GhostMtState.ofSingle s0B) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0B) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0B) f0 ∧
        (iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0 ∗
               ownSpecStateFrag (MtState.ofSingle s0A) k0 ∗
               effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤, ⊤}=> wpRef (Extra := Extra) Program.pureMem obs stepSpec mainTid ⊤ imgB.entry)) :
    Arm64.Process.ElfRefines elfB elfA pre obs Program.pureMem cpuPre :=
  elfRefines_adequacy (Extra := Extra) hparseB hparseA osTracePrefixMono_pureMem hrun

/-- Convenience specialization of `elfRefines_adequacy_fullState` to `Program.pureMem`, discharging
    `OsTracePrefixMono Program.pureMem` automatically via `osTracePrefixMono_pureMem`. -/
theorem elfRefines_adequacy_fullState_pureMem {Extra : Nat → Iris.GFunctor}
    (g : VaGranularity := .gib64)
    {elfB elfA : List (BitVec 8)} {imgB imgA : ElfImage}
    {pre : ProcessInputs → Prop} {Ev Out : Type} {obs : ProcessObserver Ev Out}
    {cpuPre : CpuProfile → Prop}
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0B s0A k0 rem stepSpec,
        imgB.loadState inputs cpu = .ok s0B ∧
        imgA.loadState inputs cpu = .ok s0A ∧
        (iprop(singleThread (Extra := Extra) (.own 1) ∗
               ownMtFrag (atTid mainTid (fullStateFragAtRef g s0B)) ∗
               ownSpecStateFrag (MtState.ofSingle s0A) k0 ∗
               effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤, ⊤}=> wpRef (Extra := Extra) Program.pureMem obs stepSpec mainTid ⊤ imgB.entry)) :
    Arm64.Process.ElfRefines elfB elfA pre obs Program.pureMem cpuPre :=
  elfRefines_adequacy_fullState (Extra := Extra) g hparseB hparseA osTracePrefixMono_pureMem hrun

end AtomSep.MtIris

end
