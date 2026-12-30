/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Semantics
public import Arm64.Trusted.Process.MtSemantics
public import Arm64.Trusted.Process.MtSignal
public import AsmCore.Linux.Env

/-!
# Reactive External Environment Model Bridges & `EnvModel.quiet` Equivalence (`ProofLib.Arm64.Concurrent.Lib.EnvModel`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Connects the open-environment reactive transition system (`MtOpenStep`,
  `MtOpenStepsTrace`, `MtOpenStepReachesTrace`, `ProcessRunsToWithEnv`,
  `ProcessPartialRunsToWithEnv`, `ElfRunsToWithEnv`, `ElfPartialRunsToWithEnv`) to the closed-world
  semantics (`MtStep`, `MtStepsTrace`, `MtStepReachesTrace`, `ProcessRunsTo`,
  `ProcessPartialRunsTo`, `ElfRunsTo`, `ElfPartialRunsTo`):
  1. **`ioTrace` obliviousness of `MtStep` & `mtStepEffects`**: proves `MtStep` preserves and
     ignores `ms.shared.ioTrace`, establishing an exact bisimulation via `mtWithIoTrace`.
  2. **`EnvModel.quiet` exact backward-compatibility equivalences**: proves `mtOpenStep_quiet_iff`,
     `mtOpenStepsTrace_quiet_iff`, `mtOpenStepReachesTrace_quiet_iff`,
     `processRunsToWithEnv_quiet_iff`, `processPartialRunsToWithEnv_quiet_iff`,
     `elfRunsToWithEnv_quiet_iff`, and `elfPartialRunsToWithEnv_quiet_iff` (universally quantified
     over `cpuPre : CpuProfile → Prop`, plus zero-hypothesis corollaries for `oom := False` and
     `oom := True`).
  3. **Reactive injection & combinator characterizations**: exact stepping lemmas for
     `MtEnvStep` (process-directed signal, thread-directed signal, monotonic clock tick) and
     `EnvModel.{quiet,arbitraryTime,signalOnce,signalOnceAfter,signalSchedule}`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore

/-! ## 1. `ioTrace` Obliviousness of Internal Multi-Threaded Steps -/

/-- Replace only `ms.shared.ioTrace` with `io`, leaving all architectural, memory, thread,
    signal, and clock state identical. -/
@[expose] def mtWithIoTrace (ms : MtState) (io : List ExtEvent) : MtState :=
  { ms with shared := { ms.shared with ioTrace := io } }

/-- A predicate on `MtState` that does not depend on `ms.shared.ioTrace`. -/
@[expose] def IoTraceOblivious (P : MtState → Prop) : Prop :=
  ∀ ms io, P (mtWithIoTrace ms io) ↔ P ms

theorem ioTraceOblivious_const (p : Prop) : IoTraceOblivious (fun _ => p) :=
  fun _ _ => Iff.rfl

theorem ioTraceOblivious_and {P Q : MtState → Prop}
    (hP : IoTraceOblivious P) (hQ : IoTraceOblivious Q) :
    IoTraceOblivious (fun s => P s ∧ Q s) :=
  fun ms io => and_congr (hP ms io) (hQ ms io)

theorem ioTraceOblivious_or {P Q : MtState → Prop}
    (hP : IoTraceOblivious P) (hQ : IoTraceOblivious Q) :
    IoTraceOblivious (fun s => P s ∨ Q s) :=
  fun ms io => or_congr (hP ms io) (hQ ms io)

theorem mtWithIoTrace_self (ms : MtState) : mtWithIoTrace ms ms.shared.ioTrace = ms := by
  cases ms with
  | mk sh th =>
    cases sh with
    | mk sl ic cpu =>
      cases sl; rfl

theorem mtWithIoTrace_idem (ms : MtState) (io₁ io₂ : List ExtEvent) :
    mtWithIoTrace (mtWithIoTrace ms io₁) io₂ = mtWithIoTrace ms io₂ := rfl

theorem mtAppendIoTrace_eq_mtWithIoTrace (ms : MtState) (evs : List ExtEvent) :
    mtAppendIoTrace ms evs = mtWithIoTrace ms (ms.shared.ioTrace ++ evs) := by
  unfold mtAppendIoTrace
  cases evs with
  | nil => simp [mtWithIoTrace_self]
  | cons e es => rfl

theorem mtWithIoTrace_procStatus (ms : MtState) (io : List ExtEvent) :
    (mtWithIoTrace ms io).procStatus = ms.procStatus := rfl

theorem mtWithIoTrace_toLinuxOsState (ms : MtState) (io : List ExtEvent) :
    (mtWithIoTrace ms io).toLinuxOsState = ms.toLinuxOsState := rfl

theorem ioTraceOblivious_of_toLinuxOsState (P : LinuxOsState → Prop) :
    IoTraceOblivious (fun s => P s.toLinuxOsState) :=
  fun _ _ => Iff.rfl

theorem mtWithIoTrace_processTerminatedOutcome_iff (ms : MtState) (io : List ExtEvent)
    (out : ProcessOutcome) :
    ProcessTerminatedOutcome (mtWithIoTrace ms io) out ↔ ProcessTerminatedOutcome ms out := Iff.rfl

theorem mtWithIoTrace_toThreadSingle (ms : MtState) (ts : ThreadState) (io : List ExtEvent) :
    (mtWithIoTrace ms io).toThreadSingle ts = ms.toThreadSingle ts := rfl

theorem mtWithIoTrace_setThread (ms : MtState) (tid : Tid) (ts : ThreadState) (io : List ExtEvent) :
    (mtWithIoTrace ms io).setThread tid ts = mtWithIoTrace (ms.setThread tid ts) io := rfl

theorem mtWithIoTrace_applyThreadSingle (ms : MtState) (tid : Tid) (ts : ThreadState)
    (s' : Arm64.State) (newMon : Option ExclMonitor) (inv : Bool) (io : List ExtEvent) :
    (mtWithIoTrace ms io).applyThreadSingle tid ts s' newMon inv =
      mtWithIoTrace (ms.applyThreadSingle tid ts s' newMon inv) io := rfl

private theorem quiet_envState_eq (a b : AsmCore.EnvModel.quiet.EnvState) : a = b := by
  cases a; cases b; rfl

private theorem ite_t {p : Prop} [Decidable p] {a b : Prop} (h : p) :
    (if p then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_f {p : Prop} [Decidable p] {a b : Prop} (h : ¬ p) :
    (if p then a else b) = b := by simp only [h, ↓reduceIte]

private theorem if_imp {p : Prop} [Decidable p] {A B C D : Prop}
    (h1 : p → A → C) (h2 : ¬ p → B → D)
    (h : if p then A else B) : if p then C else D := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h ⊢; exact h1 hp h
  · simp only [hp, ↓reduceIte] at h ⊢; exact h2 hp h

private theorem if_elim {p : Prop} [Decidable p] {A B C : Prop}
    (h1 : p → A → C) (h2 : ¬ p → B → C)
    (h : if p then A else B) : C := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact h1 hp h
  · simp only [hp, ↓reduceIte] at h; exact h2 hp h

private theorem mtRetVal_ioTrace_eq {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {ret : BitVec 64}
    (h : mtRetVal ms tid ts ret ms') : ms'.shared.ioTrace = ms.shared.ioTrace := by
  obtain ⟨_, _, _, rfl⟩ := h; rfl

private theorem mtRetVal_mtWithIoTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {ret : BitVec 64}
    (h : mtRetVal ms tid ts ret ms') (io : List ExtEvent) :
    mtRetVal (mtWithIoTrace ms io) tid ts ret (mtWithIoTrace ms' io) := by
  obtain ⟨sve', hvl, hmp, rfl⟩ := h; exact ⟨sve', hvl, hmp, rfl⟩

private theorem cloneAllocAndPtid_elim {vaLim : Nat} {mainT : Tid} {flags ptidAddr : BitVec 64}
    {mem : Memory} {isFresh : Tid → Prop}
    {onErr : BitVec 64 → Prop} {onPart : Prop} {onOk : Tid → Bool → Memory → Prop} {R : Prop}
    (hErr : ∀ e, onErr e → R) (hPart : onPart → R) (hOk : ∀ t dw m, onOk t dw m → R)
    (h : cloneAllocAndPtid vaLim mainT flags ptidAddr mem isFresh onErr onPart onOk) : R := by
  unfold cloneAllocAndPtid at h
  rcases h with ⟨e, _, he⟩ | ⟨ct, _, _, _, _, hrest⟩
  · exact hErr e he
  · exact if_elim (fun _ hp => hPart hp) (fun _ ho => hOk ct _ _ ho) hrest

private theorem cloneAllocAndPtid_mono {vaLim : Nat} {mainT : Tid} {flags ptidAddr : BitVec 64}
    {mem : Memory} {isFresh : Tid → Prop}
    {onErr₁ onErr₂ : BitVec 64 → Prop} {onPart₁ onPart₂ : Prop}
    {onOk₁ onOk₂ : Tid → Bool → Memory → Prop}
    (hErr : ∀ e, onErr₁ e → onErr₂ e) (hPart : onPart₁ → onPart₂)
    (hOk : ∀ t dw m, onOk₁ t dw m → onOk₂ t dw m)
    (h : cloneAllocAndPtid vaLim mainT flags ptidAddr mem isFresh onErr₁ onPart₁ onOk₁) :
    cloneAllocAndPtid vaLim mainT flags ptidAddr mem isFresh onErr₂ onPart₂ onOk₂ := by
  unfold cloneAllocAndPtid at h ⊢
  rcases h with ⟨e, he0, he⟩ | ⟨ct, h1, h2, h3, h4, hrest⟩
  · exact Or.inl ⟨e, he0, hErr e he⟩
  · refine Or.inr ⟨ct, h1, h2, h3, h4, ?_⟩
    exact if_imp (fun _ hp => hPart hp) (fun _ ho => hOk ct _ _ ho) hrest

private theorem mtCloneStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtCloneStep ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtCloneStep (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  constructor
  · unfold MtCloneStep at h
    refine if_elim (fun _ heq => by subst heq; rfl) (fun _ ⟨_, _, _, hc⟩ => ?_) h
    exact cloneAllocAndPtid_elim (fun _ heq => by subst heq; rfl) (fun heq => by subst heq; rfl)
      (fun _ _ _ ⟨_, _, _, _, heq⟩ => by subst heq; rfl) hc
  · intro io
    unfold MtCloneStep at h ⊢
    refine if_imp (fun _ heq => by subst heq; rfl) (fun _ ⟨sP, hvl, hmp, hc⟩ => ⟨sP, hvl, hmp, ?_⟩) h
    exact cloneAllocAndPtid_mono
      (fun _ heq => by subst heq; rfl)
      (fun heq => by subst heq; rfl)
      (fun _ _ _ ⟨cf, sc, h1, h2, heq⟩ => ⟨cf, sc, h1, h2, by subst heq; rfl⟩)
      hc

private theorem mtExitThreadStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtExitThreadStep ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtExitThreadStep (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  unfold MtExitThreadStep at h
  obtain ⟨isLast, sve', hvl, hmp, hiff, hbody⟩ := h
  constructor
  · refine if_elim (fun _ heq => by subst heq; rfl) (fun _ hinner => ?_) hbody
    dsimp (config := { zetaHave := true }) only [] at hinner
    split at hinner
    · subst hinner; rfl
    · subst hinner; rfl
    · subst hinner; rfl
    · obtain ⟨_, _, _, _, _, heq⟩ := hinner; subst heq; rfl
  · intro io
    have hmem : (mtWithIoTrace ms io).shared.mem = ms.shared.mem := rfl
    unfold MtExitThreadStep
    refine ⟨isLast, sve', hvl, hmp, hiff, ?_⟩
    refine if_imp (fun _ heq => by subst heq; rfl) (fun _ hinner => ?_) hbody
    dsimp (config := { zetaHave := true }) only [] at hinner ⊢
    simp only [hmem]
    split at hinner
    · subst hinner; rfl
    · subst hinner; rfl
    · subst hinner; rfl
    · obtain ⟨w, ws, hnd, hlen, hw, heq⟩ := hinner
      exact ⟨w, ws, hnd, hlen, hw, by subst heq; rfl⟩

private theorem mtExitGroupStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtExitGroupStep ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtExitGroupStep (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  obtain ⟨sve', hvl, hmp, rfl⟩ := h
  exact ⟨rfl, fun io => ⟨sve', hvl, hmp, rfl⟩⟩

private theorem mtFutexStep_ioTrace_eq {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtFutexStep ms tid ts ms') : ms'.shared.ioTrace = ms.shared.ioTrace := by
  unfold MtFutexStep at h
  extract_lets s uaddr op val timeout val2 uaddr2 val3 isPrivate cmd isWaitBitset isWakeBitset isCmpRequeue at h
  by_cases h1 : (cmd == FUTEX_WAIT || isWaitBitset) = true
  · rw [ite_t h1] at h
    by_cases h1a : (timeout != 0#64) = true
    · rw [ite_t h1a] at h; rw [h]; rfl
    · rw [ite_f h1a] at h
      obtain ⟨_, _, _, h⟩ := h
      by_cases h1b : (isWaitBitset && val3 == 0#32) = true
      · rw [ite_t h1b] at h; rw [h]; rfl
      · rw [ite_f h1b] at h
        cases hkc : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;> simp only [hkc] at h
        · by_cases h1c : (!ms.shared.mem.allPerm (·.r) uaddr 4) = true
          · rw [ite_t h1c] at h; rw [h]; rfl
          · rw [ite_f h1c] at h
            by_cases h1d : (!ms.shared.mem.canRead uaddr 4) = true
            · rw [ite_t h1d] at h; rw [h]; rfl
            · rw [ite_f h1d] at h
              by_cases h1e : (ms.shared.mem.read32 uaddr != val) = true
              · rw [ite_t h1e] at h; rw [h]; rfl
              · rw [ite_f h1e] at h; rw [h]; rfl
        · rw [h]; rfl
        · rw [h]; rfl
  · rw [ite_f h1] at h
    by_cases h2 : (cmd == FUTEX_WAKE || isWakeBitset) = true
    · rw [ite_t h2] at h
      obtain ⟨_, _, _, h⟩ := h
      by_cases h2a : (isWakeBitset && val3 == 0#32) = true
      · rw [ite_t h2a] at h; rw [h]; rfl
      · rw [ite_f h2a] at h
        cases hkc : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;> simp only [hkc] at h
        · obtain ⟨_, _, _, _, _, heq⟩ := h; rw [heq]
        · rw [h]; rfl
        · rw [h]; rfl
    · rw [ite_f h2] at h
      by_cases h3 : (cmd == FUTEX_REQUEUE || isCmpRequeue) = true
      · rw [ite_t h3] at h
        obtain ⟨_, _, _, h⟩ := h
        by_cases h3a : (val.slt 0#32 || val2.slt 0#32) = true
        · rw [ite_t h3a] at h; rw [h]; rfl
        · rw [ite_f h3a] at h
          cases hkc1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;> simp only [hkc1] at h
          · cases hkc2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate false <;> simp only [hkc2] at h
            · by_cases h3b : (isCmpRequeue && !ms.shared.mem.allPerm (·.r) uaddr 4) = true
              · rw [ite_t h3b] at h; rw [h]; rfl
              · rw [ite_f h3b] at h
                by_cases h3c : (isCmpRequeue && !ms.shared.mem.canRead uaddr 4) = true
                · rw [ite_t h3c] at h; rw [h]; rfl
                · rw [ite_f h3c] at h
                  by_cases h3d : (isCmpRequeue && ms.shared.mem.read32 uaddr != val3) = true
                  · rw [ite_t h3d] at h; rw [h]; rfl
                  · rw [ite_f h3d] at h
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩ := h; rw [heq]
            · rw [h]; rfl
            · rw [h]; rfl
          · rw [h]; rfl
          · rw [h]; rfl
      · rw [ite_f h3] at h
        by_cases h4 : (cmd == FUTEX_WAKE_OP) = true
        · rw [ite_t h4] at h
          obtain ⟨_, _, _, h⟩ := h
          cases hkc1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;> simp only [hkc1] at h
          · cases hkc2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate true <;> simp only [hkc2] at h
            · rcases hdec : futexWakeOpDecode val3 with ⟨opCode, cmpCode, oparg, cmparg⟩
              simp only [hdec] at h
              cases hop : futexWakeOpCompute opCode 0#32 oparg <;> simp only [hop] at h
              · rw [h]; rfl
              · by_cases h4a : (!ms.shared.mem.allPerm (·.r) uaddr2 4 || !ms.shared.mem.canWrite uaddr2 4) = true
                · rw [ite_t h4a] at h; rw [h]; rfl
                · rw [ite_f h4a] at h
                  by_cases h4b : (!ms.shared.mem.canRead uaddr2 4) = true
                  · rw [ite_t h4b] at h; rw [h]; rfl
                  · rw [ite_f h4b] at h
                    cases hcmp : futexWakeOpCmp cmpCode (ms.shared.mem.read32 uaddr2) cmparg <;>
                      (rw [hcmp] at h; dsimp only [] at h)
                    · rw [h]
                    · obtain ⟨_, _, _, _, _, _, _, _, _, _, heq⟩ := h; rw [heq]
            · rw [h]; rfl
            · rw [h]; rfl
          · rw [h]; rfl
          · rw [h]; rfl
        · rw [ite_f h4] at h; rw [h]; rfl

private theorem mtFutexStep_mtWithIoTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtFutexStep ms tid ts ms') (io : List ExtEvent) :
    MtFutexStep (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  have hmem : (mtWithIoTrace ms io).shared.mem = ms.shared.mem := rfl
  unfold MtFutexStep at h ⊢
  extract_lets s uaddr op val timeout val2 uaddr2 val3 isPrivate cmd isWaitBitset isWakeBitset isCmpRequeue at h
  refine if_imp ?_ ?_ h
  · intro _ h
    refine if_imp (fun _ heq => by subst heq; rfl) (fun _ ⟨s', h1, h2, h⟩ => ⟨s', h1, h2, ?_⟩) h
    refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
    cases hkc : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;>
      (simp only [hkc] at h; dsimp only [s, uaddr, op, isPrivate] at hkc; simp only [mtWithIoTrace_toThreadSingle, hmem, hkc])
    · refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
      refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
      exact if_imp (fun _ heq => by subst heq; rfl) (fun _ heq => by subst heq; rfl) h
    · subst h; rfl
    · subst h; rfl
  · intro _ h
    refine if_imp ?_ ?_ h
    · intro _ ⟨s', h1, h2, h⟩
      refine ⟨s', h1, h2, ?_⟩
      refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
      cases hkc : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;>
        (simp only [hkc] at h; dsimp only [s, uaddr, op, isPrivate] at hkc; simp only [mtWithIoTrace_toThreadSingle, hmem, hkc])
      · obtain ⟨w, ws, a, b, c, rfl⟩ := h; exact ⟨w, ws, a, b, c, rfl⟩
      · subst h; rfl
      · subst h; rfl
    · intro _ h
      refine if_imp ?_ ?_ h
      · intro _ ⟨s', h1, h2, h⟩
        refine ⟨s', h1, h2, ?_⟩
        refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
        cases hkc1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;>
          (simp only [hkc1] at h; dsimp only [s, uaddr, op, isPrivate] at hkc1; simp only [mtWithIoTrace_toThreadSingle, hmem, hkc1])
        · cases hkc2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate false <;>
            (simp only [hkc2] at h; dsimp only [s, uaddr2, op, isPrivate] at hkc2; simp only [])
          · refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
            refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
            exact if_imp (fun _ heq => by subst heq; rfl)
              (fun _ h => by obtain ⟨w, r, ws, a, b, c, d, e, f, g, k, rfl⟩ := h
                             exact ⟨w, r, ws, a, b, c, d, e, f, g, k, rfl⟩) h
          · subst h; rfl
          · subst h; rfl
        · subst h; rfl
        · subst h; rfl
      · intro _ h
        refine if_imp ?_ (fun _ heq => by subst heq; rfl) h
        intro _ ⟨s', h1, h2, h⟩
        refine ⟨s', h1, h2, ?_⟩
        cases hkc1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false <;>
          (simp only [hkc1] at h; dsimp only [s, uaddr, op, isPrivate] at hkc1; simp only [mtWithIoTrace_toThreadSingle, hmem, hkc1])
        · cases hkc2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate true <;>
            (simp only [hkc2] at h; dsimp only [s, uaddr2, op, isPrivate] at hkc2; simp only [])
          · rcases hdec : futexWakeOpDecode val3 with ⟨opCode, cmpCode, oparg, cmparg⟩
            simp only [hdec] at h
            dsimp only []
            cases hop : futexWakeOpCompute opCode 0#32 oparg <;> simp only [hop] at h ⊢
            · subst h; rfl
            · refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
              refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
              cases hcmp : futexWakeOpCmp cmpCode (ms.shared.mem.read32 uaddr2) cmparg <;>
                (rw [hcmp] at h; dsimp only [] at h ⊢)
              · subst h; rfl
              · obtain ⟨w1, w2, ws, a, b, c, d, e, f, g, rfl⟩ := h
                exact ⟨w1, w2, ws, a, b, c, d, e, f, g, rfl⟩
          · subst h; rfl
          · subst h; rfl
        · subst h; rfl
        · subst h; rfl

private theorem mtTgkillStep_ioTrace_eq {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtTgkillStep prog ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace := by
  unfold MtTgkillStep at h
  refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
  refine if_elim ?_ ?_ h
  · intro _ h
    split at h
    · refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
      exact if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ heq => by subst heq; rfl) h
    · exact if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ heq => by subst heq; rfl) h
  · intro _ h
    split at h
    · exact mtRetVal_ioTrace_eq h
    · refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
      refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
      refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
      refine if_elim ?_ ?_ h
      · intro _ h
        rcases h with ⟨_, _, _, rfl⟩ | ⟨_, hmt⟩
        · rfl
        · dsimp (config := { zetaHave := true }) only [] at hmt
          exact if_elim (fun _ h => mtRetVal_ioTrace_eq h)
            (fun _ h => by obtain ⟨_, _, _, rfl⟩ := h; rfl) hmt
      · intro _ h
        refine if_elim ?_ (fun _ heq => by subst heq; rfl) h
        intro _ h
        dsimp (config := { zetaHave := true }) only [] at h
        exact if_elim (fun _ h => mtRetVal_ioTrace_eq h)
          (fun _ h => by obtain ⟨_, _, _, rfl⟩ := h; split <;> rfl) h

private theorem mtTgkillStep_mtWithIoTrace {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtTgkillStep prog ms tid ts ms') (io : List ExtEvent) :
    MtTgkillStep prog (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  unfold MtTgkillStep at h ⊢
  refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
  refine if_imp ?_ ?_ h
  · intro _ h
    split at h <;> (rename_i heq; simp only [mtWithIoTrace, heq])
    · refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
      exact if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ heq => by subst heq; rfl) h
    · exact if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ heq => by subst heq; rfl) h
  · intro _ h
    split at h <;> (rename_i heq; simp only [mtWithIoTrace, heq])
    · exact mtRetVal_mtWithIoTrace h io
    · refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
      refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
      refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
      refine if_imp ?_ ?_ h
      · intro _ h
        rcases h with ⟨hno, s', hev, rfl⟩ | ⟨hno, hmt⟩
        · exact Or.inl ⟨hno, s', hev, rfl⟩
        · refine Or.inr ⟨hno, ?_⟩
          dsimp (config := { zetaHave := true }) only [] at hmt ⊢
          exact if_imp (fun _ h => mtRetVal_mtWithIoTrace h io)
            (fun _ h => by obtain ⟨s', h1, h2, rfl⟩ := h; exact ⟨s', h1, h2, rfl⟩) hmt
      · intro _ h
        refine if_imp ?_ (fun _ heq => by subst heq; rfl) h
        intro _ h
        dsimp (config := { zetaHave := true }) only [] at h ⊢
        exact if_imp (fun _ h => mtRetVal_mtWithIoTrace h io)
          (fun _ h => by obtain ⟨s', h1, h2, rfl⟩ := h; exact ⟨s', h1, h2, by split <;> rfl⟩) h

private theorem mtRtSigprocmaskStep_ioTrace_eq {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtRtSigprocmaskStep prog ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace := by
  unfold MtRtSigprocmaskStep at h
  dsimp (config := { zetaHave := true }) only [] at h
  refine if_elim (fun _ h => by obtain ⟨_, _, rfl⟩ := h; rfl) (fun _ h => ?_) h
  refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
  refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
  refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
  refine if_elim (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
  refine if_elim (fun _ h => mtRetVal_ioTrace_eq h) (fun _ h => ?_) h
  refine if_elim (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
  exact if_elim (fun _ heq => by subst heq; rfl) (fun _ h => by obtain ⟨_, _, _, rfl⟩ := h; rfl) h

private theorem mtRtSigprocmaskStep_mtWithIoTrace {prog : Arm64.Program} {ms ms' : MtState}
    {tid : Tid} {ts : ThreadState} (h : MtRtSigprocmaskStep prog ms tid ts ms')
    (io : List ExtEvent) :
    MtRtSigprocmaskStep prog (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  unfold MtRtSigprocmaskStep at h ⊢
  dsimp (config := { zetaHave := true }) only [] at h ⊢
  refine if_imp (fun _ h => by obtain ⟨s', hev, rfl⟩ := h; exact ⟨s', hev, rfl⟩) (fun _ h => ?_) h
  refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
  refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
  refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
  refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
  refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
  refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
  exact if_imp (fun _ heq => by subst heq; rfl)
    (fun _ h => by obtain ⟨s', h1, h2, rfl⟩ := h; exact ⟨s', h1, h2, rfl⟩) h

private theorem mtRtSigprocmaskStep_ioTrace {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtRtSigprocmaskStep prog ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtRtSigprocmaskStep prog (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) :=
  ⟨mtRtSigprocmaskStep_ioTrace_eq h, mtRtSigprocmaskStep_mtWithIoTrace h⟩

private theorem forceSigsegvState_ioTrace_eq (ms : MtState) (ts : ThreadState) (msg : String) :
    (forceSigsegvState ms ts msg).shared.ioTrace = ms.shared.ioTrace := by
  unfold forceSigsegvState
  dsimp (config := { zetaHave := true }) only []
  split <;> rfl

private theorem forceSigsegvState_mtWithIoTrace (ms : MtState) (ts : ThreadState) (msg : String)
    (io : List ExtEvent) :
    mtWithIoTrace (forceSigsegvState ms ts msg) io =
      forceSigsegvState (mtWithIoTrace ms io) ts msg := by
  unfold forceSigsegvState
  dsimp (config := { zetaHave := true }) only [mtWithIoTrace]
  split <;> rfl

private theorem mtSigReturnStep_ioTrace_eq {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {fromTrampoline : Bool} (h : MtSigReturnStep ms tid ts ms' fromTrampoline) :
    ms'.shared.ioTrace = ms.shared.ioTrace := by
  unfold MtSigReturnStep at h
  dsimp (config := { zetaHave := true }) only [] at h
  refine if_elim (fun _ heq => by subst heq; exact forceSigsegvState_ioTrace_eq _ _ _) (fun _ h => ?_) h
  refine if_elim (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
  split at h
  · subst h; exact forceSigsegvState_ioTrace_eq _ _ _
  · split at h
    · subst h; exact forceSigsegvState_ioTrace_eq _ _ _
    · subst h; rfl
    · obtain ⟨_, _, _, rfl⟩ := h; rfl

private theorem mtSigReturnStep_mtWithIoTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {fromTrampoline : Bool} (h : MtSigReturnStep ms tid ts ms' fromTrampoline)
    (io : List ExtEvent) :
    MtSigReturnStep (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) fromTrampoline := by
  have hmem : (mtWithIoTrace ms io).shared.mem = ms.shared.mem := rfl
  have hcpu : (mtWithIoTrace ms io).shared.cpu = ms.shared.cpu := rfl
  unfold MtSigReturnStep at h ⊢
  dsimp (config := { zetaHave := true }) only [] at h ⊢
  refine if_imp (fun _ heq => by subst heq; exact forceSigsegvState_mtWithIoTrace _ _ _ _) (fun _ h => ?_) h
  refine if_imp (fun _ heq => by subst heq; rfl) (fun _ h => ?_) h
  cases hps : decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) with
  | none => simp only [hmem, hps] at h ⊢; subst h; exact forceSigsegvState_mtWithIoTrace _ _ _ _
  | some p =>
    simp only [hmem, hps] at h ⊢
    cases hres : parseReservedRecs ms.shared.mem ms.shared.cpu (ts.sp + OFF_SF_MC_RESERVED) 256 0 none with
    | badFrame => simp only [hcpu, hres] at h ⊢; subst h; exact forceSigsegvState_mtWithIoTrace _ _ _ _
    | unmodeled msg => simp only [hcpu, hres] at h ⊢; subst h; rfl
    | ok fpsr' fpcr' vregs' =>
      simp only [hcpu, hres] at h ⊢
      obtain ⟨s', h1, h2, rfl⟩ := h; exact ⟨s', h1, h2, rfl⟩

private theorem mtSigReturnStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {fromTrampoline : Bool} (h : MtSigReturnStep ms tid ts ms' fromTrampoline) :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtSigReturnStep (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) fromTrampoline :=
  ⟨mtSigReturnStep_ioTrace_eq h, mtSigReturnStep_mtWithIoTrace h⟩

private theorem mtRtSigactionFlushStep_ioTrace {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtRtSigactionFlushStep prog ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtRtSigactionFlushStep prog (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  obtain ⟨s', hev, rfl⟩ := h
  exact ⟨rfl, fun _ => ⟨s', hev, rfl⟩⟩

private theorem mtClockGettimeStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {ns : Nat}
    (h : MtClockGettimeStep ms tid ts ns ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtClockGettimeStep (mtWithIoTrace ms io) tid ts ns (mtWithIoTrace ms' io) := by
  constructor
  · unfold MtClockGettimeStep at h
    exact if_elim (fun _ h => mtRetVal_ioTrace_eq h)
      (fun _ h => by obtain ⟨_, _, _, rfl⟩ := h; rfl) h
  · intro io
    unfold MtClockGettimeStep at h ⊢
    refine if_imp (fun _ h => mtRetVal_mtWithIoTrace h io) (fun _ h => ?_) h
    obtain ⟨s', h1, h2, heq⟩ := h
    refine ⟨s', h1, h2, ?_⟩
    have h_eq : ∀ (m : Memory) (th' : Tid → Option ThreadState) (ts' : ThreadState),
        mtWithIoTrace ({ ms with
          shared := { ms.shared with mem := m }
          threads := th' }.setThread tid ts') io =
        ({ mtWithIoTrace ms io with
          shared := { (mtWithIoTrace ms io).shared with mem := m }
          threads := th' }.setThread tid ts') := fun _ _ _ => rfl
    exact (congrArg (fun x => mtWithIoTrace x io) heq).trans (h_eq _ _ _)

private theorem mtDeliverSigStep_ioTrace_eq {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32} (h : MtDeliverSigStep ms tid ts sig ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace := by
  unfold MtDeliverSigStep at h
  extract_lets bit fromPriv privPending' sharedPending' sa at h
  split at h
  · subst h; rfl
  split at h
  · subst h; rfl
  split at h
  · subst h; rfl
  split at h
  · cases hdisp : defaultSigDisposition sig <;> (simp only [hdisp] at h; subst h; rfl)
  split at h
  · subst h; rfl
  · split at h
    · subst h; exact forceSigsegvState_ioTrace_eq _ _ _
    · obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl

private theorem mtDeliverSigStep_mtWithIoTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32} (h : MtDeliverSigStep ms tid ts sig ms') (io : List ExtEvent) :
    MtDeliverSigStep (mtWithIoTrace ms io) tid ts sig (mtWithIoTrace ms' io) := by
  have hsa : (mtWithIoTrace ms io).shared.sigActions = ms.shared.sigActions := rfl
  have hmem : (mtWithIoTrace ms io).shared.mem = ms.shared.mem := rfl
  have hcpu : (mtWithIoTrace ms io).shared.cpu = ms.shared.cpu := rfl
  unfold MtDeliverSigStep at h ⊢
  by_cases h1 : (sig == LINUX_SIGKILL) = true
  · rw [ite_t h1] at h ⊢; subst h; rfl
  rw [ite_f h1] at h ⊢
  by_cases h2 : (sig == LINUX_SIGSTOP) = true
  · rw [ite_t h2] at h ⊢; subst h; rfl
  rw [ite_f h2] at h ⊢
  by_cases h3 : ((ms.shared.sigActions sig).handler == SIG_IGN) = true
  · rw [ite_t h3] at h; rw [hsa, ite_t h3]; subst h; rfl
  rw [ite_f h3] at h; rw [hsa, ite_f h3]
  by_cases h4 : ((ms.shared.sigActions sig).handler == SIG_DFL) = true
  · rw [ite_t h4] at h ⊢
    cases hdisp : defaultSigDisposition sig <;> (simp only [hdisp] at h ⊢; subst h; rfl)
  rw [ite_f h4] at h ⊢
  by_cases hcpuExtra : cpuHasExtraSigFrameRecords ms.shared.cpu = true
  · rw [ite_t hcpuExtra] at h; rw [hcpu, ite_t hcpuExtra]; subst h; rfl
  rw [ite_f hcpuExtra] at h; rw [hcpu, ite_f hcpuExtra]
  extract_lets useAlt2 spTop2 nextFrame2 frameAddr2 okBounds2
  have hok2 : okBounds2 = sigDeliverOkBounds ms ts sig := by
    dsimp only [okBounds2, frameAddr2, nextFrame2, spTop2, useAlt2, sigDeliverOkBounds]
    rw [hmem]
  rw [hok2]
  unfold sigDeliverOkBounds
  generalize RT_SIGFRAME_TOTAL_BYTES = ntot at h ⊢
  generalize Mem.canWrite = cw at h ⊢
  by_cases h5 : (!(let sa := ms.shared.sigActions sig
    let useAlt := (sa.flags &&& SA_ONSTACK) != 0#64 && ts.sigAltStack.size != 0#64 && !ts.sigAltStack.onSigStack ts.sp
    let spTop := if useAlt then ts.sigAltStack.sp + ts.sigAltStack.size else ts.sp
    let nextFrame := (spTop - 16#64) &&& ~~~15#64
    let frameAddr := nextFrame - BitVec.ofNat 64 RT_SIGFRAME_SIZE
    decide (frameAddr.toNat + ntot ≤ USER_VA_LIMIT) &&
    decide (frameAddr.toNat ≤ spTop.toNat) &&
    cw ms.shared.mem frameAddr ntot)) = true
  · rw [ite_t h5] at h ⊢; subst h; exact forceSigsegvState_mtWithIoTrace _ _ _ _
  · rw [ite_f h5] at h ⊢
    obtain ⟨s', siPid, siUid, h1', h2', rfl⟩ := h
    refine ⟨s', siPid, siUid, h1', h2', ?_⟩
    rw [← mtWithIoTrace_setThread]
    dsimp (config := { zeta := true, zetaHave := true, zetaDelta := true }) only []
    generalize @writeRtSigFrame = wf2
    generalize MtState.invalidateOtherMonitors = inv2
    rfl

private theorem mtDeliverSigStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32} (h : MtDeliverSigStep ms tid ts sig ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtDeliverSigStep (mtWithIoTrace ms io) tid ts sig (mtWithIoTrace ms' io) :=
  ⟨mtDeliverSigStep_ioTrace_eq h, mtDeliverSigStep_mtWithIoTrace h⟩

private theorem mtFutexSignalWakeStep_ioTrace {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32} (h : MtFutexSignalWakeStep ms tid ts sig ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtFutexSignalWakeStep (mtWithIoTrace ms io) tid ts sig (mtWithIoTrace ms' io) := by
  obtain ⟨sve', hvl, hmp, hdisj⟩ := h
  rcases hdisj with rfl | ⟨h1, h2, h3, h4, h5, rfl⟩
  · exact ⟨rfl, fun _ => ⟨sve', hvl, hmp, Or.inl rfl⟩⟩
  · exact ⟨rfl, fun _ => ⟨sve', hvl, hmp, Or.inr ⟨h1, h2, h3, h4, h5, rfl⟩⟩⟩

private theorem mtSvcStep_ioTrace_eq {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtSvcStep prog ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace := by
  unfold MtSvcStep at h
  cases hth : prog.threading <;> simp only [hth] at h
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · refine if_elim (fun _ h => (mtCloneStep_ioTrace h).1) (fun _ h => ?_) h
    refine if_elim (fun _ h => (mtExitThreadStep_ioTrace h).1) (fun _ h => ?_) h
    refine if_elim (fun _ h => (mtExitGroupStep_ioTrace h).1) (fun _ h => ?_) h
    refine if_elim (fun _ h => by obtain ⟨_, _, _, rfl⟩ := h; rfl) (fun _ h => ?_) h
    refine if_elim (fun _ h => by obtain ⟨_, _, _, rfl⟩ := h; rfl) (fun _ h => ?_) h
    refine if_elim (fun _ h => mtFutexStep_ioTrace_eq h) (fun _ h => ?_) h
    refine if_elim (fun _ h => mtTgkillStep_ioTrace_eq h) (fun _ h => ?_) h
    refine if_elim (fun _ h => (mtRtSigprocmaskStep_ioTrace h).1) (fun _ h => ?_) h
    refine if_elim (fun _ h => (mtSigReturnStep_ioTrace h).1) (fun _ h => ?_) h
    refine if_elim (fun _ h => (mtRtSigactionFlushStep_ioTrace h).1) (fun _ h => ?_) h
    refine if_elim (fun _ h => (mtClockGettimeStep_ioTrace h).1) (fun _ h => ?_) h
    exact if_elim (fun _ h => by rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (fun _ h => by obtain ⟨_, _, rfl⟩ := h; rfl) h

private theorem mtSvcStep_mtWithIoTrace {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtSvcStep prog ms tid ts ms') (io : List ExtEvent) :
    MtSvcStep prog (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) := by
  unfold MtSvcStep at h ⊢
  cases hth : prog.threading <;> simp only [hth] at h ⊢
  · obtain ⟨s', hev, rfl⟩ := h; exact ⟨s', hev, rfl⟩
  · refine if_imp (fun _ h => (mtCloneStep_ioTrace h).2 io) (fun _ h => ?_) h
    refine if_imp (fun _ h => (mtExitThreadStep_ioTrace h).2 io) (fun _ h => ?_) h
    refine if_imp (fun _ h => (mtExitGroupStep_ioTrace h).2 io) (fun _ h => ?_) h
    refine if_imp (fun _ h => by obtain ⟨s', h1, h2, rfl⟩ := h; exact ⟨s', h1, h2, rfl⟩) (fun _ h => ?_) h
    refine if_imp (fun _ h => by obtain ⟨s', h1, h2, rfl⟩ := h; exact ⟨s', h1, h2, rfl⟩) (fun _ h => ?_) h
    refine if_imp (fun _ h => mtFutexStep_mtWithIoTrace h io) (fun _ h => ?_) h
    refine if_imp (fun _ h => mtTgkillStep_mtWithIoTrace h io) (fun _ h => ?_) h
    refine if_imp (fun _ h => (mtRtSigprocmaskStep_ioTrace h).2 io) (fun _ h => ?_) h
    refine if_imp (fun _ h => (mtSigReturnStep_ioTrace h).2 io) (fun _ h => ?_) h
    refine if_imp (fun _ h => (mtRtSigactionFlushStep_ioTrace h).2 io) (fun _ h => ?_) h
    refine if_imp (fun _ h => (mtClockGettimeStep_ioTrace h).2 io) (fun _ h => ?_) h
    exact if_imp (fun _ h => by
      rcases h with ⟨a, b, s', hev, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, b, s', hev, rfl⟩
      · exact Or.inr ⟨a, rfl⟩)
      (fun _ h => by obtain ⟨s', hev, rfl⟩ := h; exact ⟨s', hev, rfl⟩) h

private theorem mtSvcStep_ioTrace {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (h : MtSvcStep prog ms tid ts ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtSvcStep prog (mtWithIoTrace ms io) tid ts (mtWithIoTrace ms' io) :=
  ⟨mtSvcStep_ioTrace_eq h, mtSvcStep_mtWithIoTrace h⟩

private theorem mtStep_ioTrace_pair {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (h : MtStep prog ms tid ms') :
    ms'.shared.ioTrace = ms.shared.ioTrace ∧
    ∀ io, MtStep prog (mtWithIoTrace ms io) tid (mtWithIoTrace ms' io) := by
  cases h with
  | exec hp ht hr ha hf hns he =>
    exact ⟨rfl, fun io => MtStep.exec hp ht hr ha hf hns he⟩
  | exec_svc hp ht hr ha hf hmp hsvc =>
    have r := mtSvcStep_ioTrace hsvc
    exact ⟨r.1, fun io => MtStep.exec_svc hp ht hr ha hf hmp (r.2 io)⟩
  | exec_svc_movprfx hp ht hr ha hf hmp =>
    exact ⟨rfl, fun io => MtStep.exec_svc_movprfx hp ht hr ha hf hmp⟩
  | halt_unmapped hp ht hr ha hns hf =>
    exact ⟨rfl, fun io => MtStep.halt_unmapped hp ht hr ha hns hf⟩
  | deliver_sig hth hp ht hr ha hmp hsig hd =>
    have r := mtDeliverSigStep_ioTrace hd
    exact ⟨r.1, fun io => MtStep.deliver_sig hth hp ht hr ha hmp hsig (r.2 io)⟩
  | exec_rt_sigreturn_trampoline hth hp ht hr ha hdep hpc hsr =>
    have r := mtSigReturnStep_ioTrace hsr
    exact ⟨r.1, fun io => MtStep.exec_rt_sigreturn_trampoline hth hp ht hr ha hdep hpc (r.2 io)⟩
  | futex_signal_wake hth hp ht hr hw hsig hwk =>
    have r := mtFutexSignalWakeStep_ioTrace hwk
    exact ⟨r.1, fun io => MtStep.futex_signal_wake hth hp ht hr hw hsig (r.2 io)⟩
  | futex_spurious_wake hp ht hr hw hvl hmp =>
    exact ⟨rfl, fun io => MtStep.futex_spurious_wake hp ht hr hw hvl hmp⟩
  | futex_deadlock_stutter hp ht hr hw hnr hns =>
    exact ⟨rfl, fun io => MtStep.futex_deadlock_stutter hp ht hr hw hnr hns⟩

/-- Every internal `MtStep` leaves `ms.shared.ioTrace` unchanged. -/
theorem mtStep_ioTrace_eq {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (h : MtStep prog ms tid ms') : ms'.shared.ioTrace = ms.shared.ioTrace :=
  (mtStep_ioTrace_pair h).1

/-- Internal `MtStep` transitions commute with arbitrary `ioTrace` replacement. -/
theorem mtStep_mtWithIoTrace {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (h : MtStep prog ms tid ms') (io : List ExtEvent) :
    MtStep prog (mtWithIoTrace ms io) tid (mtWithIoTrace ms' io) :=
  (mtStep_ioTrace_pair h).2 io

/-- Exact characterization of `MtStep` starting from `mtWithIoTrace ms io`. -/
theorem mtStep_mtWithIoTrace_iff {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {io : List ExtEvent} :
    MtStep prog (mtWithIoTrace ms io) tid ms' ↔
      ∃ ms₀', MtStep prog ms tid ms₀' ∧ ms' = mtWithIoTrace ms₀' io := by
  constructor
  · intro h
    have hio : ms'.shared.ioTrace = io := mtStep_ioTrace_eq h
    have h0 : MtStep prog ms tid (mtWithIoTrace ms' ms.shared.ioTrace) := by
      simpa [mtWithIoTrace_idem, mtWithIoTrace_self] using mtStep_mtWithIoTrace h ms.shared.ioTrace
    refine ⟨mtWithIoTrace ms' ms.shared.ioTrace, h0, ?_⟩
    rw [mtWithIoTrace_idem, ← hio, mtWithIoTrace_self]
  · rintro ⟨ms₀', h0, rfl⟩
    exact mtStep_mtWithIoTrace h0 io

/-- `mtStepEffects` is completely independent of `ioTrace`. -/
theorem mtStepEffects_mtWithIoTrace (prog : Arm64.Program) (ms ms' : MtState) (tid : Tid)
    (io₁ io₂ : List ExtEvent) :
    mtStepEffects prog (mtWithIoTrace ms io₁) tid (mtWithIoTrace ms' io₂) =
      mtStepEffects prog ms tid ms' := rfl

/-! ## 2. `EnvModel.quiet` Exact Backward-Compatibility Equivalences -/

/-- `EnvModel.quiet` never permits external event injection. -/
theorem envModel_quiet_not_canInject (es es' : AsmCore.EnvModel.quiet.EnvState)
    (io : List ExtEvent) (ev : ExtEvent) :
    ¬ AsmCore.EnvModel.quiet.canInject es io ev es' :=
  fun h => h

/-- Exact single-step characterization of `MtOpenStep prog .quiet`: only `.internal` steps occur,
    recording `mtStepExtOutputs` onto `ioTrace`, with `EnvState = Unit` unchanged. -/
theorem mtOpenStep_quiet_iff (prog : Arm64.Program)
    (ms ms' : MtState) (es es' : AsmCore.EnvModel.quiet.EnvState) :
    MtOpenStep prog AsmCore.EnvModel.quiet (ms, es) (ms', es') ↔
      (∃ ms₀', MtStepU prog ms ms₀' ∧ ms' = mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀')) ∧
      es' = es := by
  constructor
  · intro h
    cases h with
    | internal hstep =>
      exact ⟨⟨_, ⟨_, hstep⟩, rfl⟩, quiet_envState_eq _ _⟩
    | external _ hcan _ =>
      exact False.elim hcan
  · rintro ⟨⟨ms₀', ⟨tid, hstep⟩, rfl⟩, hunit⟩
    have hraw : MtOpenStep prog AsmCore.EnvModel.quiet (ms, es)
        (mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀'),
         AsmCore.EnvModel.quiet.applyOutputs es (mtStepExtOutputs ms ms₀')) :=
      MtOpenStep.internal hstep
    have hes : AsmCore.EnvModel.quiet.applyOutputs es (mtStepExtOutputs ms ms₀') = es' :=
      quiet_envState_eq _ _
    rwa [hes] at hraw

/-- Progress (`∃ p', MtOpenStep prog .quiet (ms, es) p'`) is equivalent to closed-world progress
    (`∃ ms', MtStepU prog ms ms'`). -/
theorem mtOpenStep_quiet_exists_iff (prog : Arm64.Program)
    (ms : MtState) (es : AsmCore.EnvModel.quiet.EnvState) :
    (∃ p', MtOpenStep prog AsmCore.EnvModel.quiet (ms, es) p') ↔ (∃ ms', MtStepU prog ms ms') := by
  constructor
  · rintro ⟨⟨ms', es'⟩, h⟩
    obtain ⟨⟨ms₀', hstep, _⟩, _⟩ := (mtOpenStep_quiet_iff prog ms ms' es es').mp h
    exact ⟨ms₀', hstep⟩
  · rintro ⟨ms₀', hstep⟩
    exact ⟨(mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀'), es),
      (mtOpenStep_quiet_iff prog ms _ es es).mpr ⟨⟨ms₀', hstep, rfl⟩, rfl⟩⟩

/-- Every `MtOpenStepsTrace prog .quiet` run projects back to an identical-effect `MtStepsTrace`
    run modulo `ioTrace`. -/
theorem mtOpenStepsTrace_quiet_to_mtStepsTrace {prog : Arm64.Program}
    {ms ms' : MtState} {es es' : AsmCore.EnvModel.quiet.EnvState} {tr : List Effect}
    (h : MtOpenStepsTrace prog AsmCore.EnvModel.quiet (ms, es) (ms', es') tr) :
    MtStepsTrace prog ms (mtWithIoTrace ms' ms.shared.ioTrace) tr := by
  have hgen : ∀ p₁ p₂ tr, MtOpenStepsTrace prog AsmCore.EnvModel.quiet p₁ p₂ tr →
      MtStepsTrace prog p₁.1 (mtWithIoTrace p₂.1 p₁.1.shared.ioTrace) tr := by
    intro p₁ p₂ tr hrun
    induction hrun with
    | refl p =>
      rw [mtWithIoTrace_self]
      exact .refl p.1
    | @internal ms1 ms2 tid es1 p3 tr1 hstep hrest ih =>
      have hio2 : ms2.shared.ioTrace = ms1.shared.ioTrace := mtStep_ioTrace_eq hstep
      rw [mtAppendIoTrace_eq_mtWithIoTrace] at ih
      have htail : MtStepsTrace prog ms2 (mtWithIoTrace p3.1 ms1.shared.ioTrace) tr1 := by
        clear hrest
        have hlift : ∀ {a b : MtState} {t : List Effect},
            MtStepsTrace prog a b t → ∀ io,
              MtStepsTrace prog (mtWithIoTrace a io) (mtWithIoTrace b io) t := by
          intro a b t ht
          induction ht with
          | refl x => intro io; exact .refl (mtWithIoTrace x io)
          | @step x y z tid' t' hx _ ihy =>
            intro io
            rw [← mtStepEffects_mtWithIoTrace prog x y tid' io io]
            exact .step (mtStep_mtWithIoTrace hx io) (ihy io)
        have h1 := hlift ih ms1.shared.ioTrace
        rw [mtWithIoTrace_idem, mtWithIoTrace_idem, ← hio2, mtWithIoTrace_self] at h1
        simpa [hio2] using h1
      exact .step hstep htail
    | external _ hcan _ _ =>
      exact False.elim hcan
  exact hgen (ms, es) (ms', es') tr h

/-- Every closed-world `MtStepsTrace prog` run lifts to an `MtOpenStepsTrace prog .quiet` run
    with identical architectural `Effect` trace from any initial `ioTrace`. -/
theorem mtStepsTrace_to_mtOpenStepsTrace_quiet {prog : Arm64.Program}
    {ms ms' : MtState} {tr : List Effect}
    (h : MtStepsTrace prog ms ms' tr) :
    ∀ io, ∃ io', MtOpenStepsTrace prog AsmCore.EnvModel.quiet
      (mtWithIoTrace ms io, ()) (mtWithIoTrace ms' io', ()) tr := by
  induction h with
  | refl s =>
    intro io
    exact ⟨io, .refl _⟩
  | @step ms1 ms2 ms3 tid tr1 hstep _ ih =>
    intro io
    let ms1' := mtWithIoTrace ms1 io
    let ms2' := mtWithIoTrace ms2 io
    have hstep' : MtStep prog ms1' tid ms2' := mtStep_mtWithIoTrace hstep io
    let evs := mtStepExtOutputs ms1' ms2'
    obtain ⟨io', hrest⟩ := ih (io ++ evs)
    have happ : mtAppendIoTrace ms2' evs = mtWithIoTrace ms2 (io ++ evs) := by
      rw [mtAppendIoTrace_eq_mtWithIoTrace]
      rfl
    have heff : mtStepEffects prog ms1' tid ms2' = mtStepEffects prog ms1 tid ms2 :=
      mtStepEffects_mtWithIoTrace prog ms1 ms2 tid io io
    have hes : AsmCore.EnvModel.quiet.applyOutputs () evs = () := quiet_envState_eq _ _
    have hstepOpen : MtOpenStepsTrace prog AsmCore.EnvModel.quiet
        (ms1', ()) (mtWithIoTrace ms3 io', ()) (mtStepEffects prog ms1' tid ms2' ++ tr1) := by
      refine MtOpenStepsTrace.internal hstep' ?_
      rw [happ, hes]
      exact hrest
    rw [heff] at hstepOpen
    exact ⟨io', hstepOpen⟩

/-- Exact trace-reachability equivalence between `MtOpenStepsTrace prog .quiet` and
    `MtStepsTrace prog` for any `ioTrace`-oblivious target predicate `P`. -/
theorem mtOpenStepsTrace_quiet_iff {prog : Arm64.Program} {ms : MtState}
    {es : AsmCore.EnvModel.quiet.EnvState} {tr : List Effect} {P : MtState → Prop}
    (hP : IoTraceOblivious P) :
    (∃ ms' es', MtOpenStepsTrace prog AsmCore.EnvModel.quiet (ms, es) (ms', es') tr ∧ P ms') ↔
      (∃ ms', MtStepsTrace prog ms ms' tr ∧ P ms') := by
  constructor
  · rintro ⟨ms', es', hrun, hp⟩
    exact ⟨mtWithIoTrace ms' ms.shared.ioTrace, mtOpenStepsTrace_quiet_to_mtStepsTrace hrun,
      (hP ms' ms.shared.ioTrace).mpr hp⟩
  · rintro ⟨ms', hrun, hp⟩
    obtain ⟨io', hopen⟩ := mtStepsTrace_to_mtOpenStepsTrace_quiet hrun ms.shared.ioTrace
    rw [mtWithIoTrace_self] at hopen
    have hes : () = es := quiet_envState_eq _ _
    rw [hes] at hopen
    exact ⟨mtWithIoTrace ms' io', (), hopen, (hP ms' io').mpr hp⟩

/-- Exact demonic-reachability equivalence between `MtOpenStepReachesTrace prog .quiet` and
    `MtStepReachesTrace prog` for any `ioTrace`-oblivious terminal predicate `done`. -/
theorem mtOpenStepReachesTrace_quiet_iff {prog : Arm64.Program}
    {done : MtState → List Effect → Prop}
    (hdone : ∀ tr, IoTraceOblivious (fun s => done s tr))
    (ms : MtState) (es : AsmCore.EnvModel.quiet.EnvState) (tr : List Effect) :
    MtOpenStepReachesTrace prog AsmCore.EnvModel.quiet (fun p t => done p.1 t) (ms, es) tr ↔
      MtStepReachesTrace prog done ms tr := by
  constructor
  · intro h
    have hgen : ∀ p t, MtOpenStepReachesTrace prog AsmCore.EnvModel.quiet (fun q u => done q.1 u) p t →
        MtStepReachesTrace prog done p.1 t := by
      intro p t hreach
      induction hreach with
      | here hd => exact .here hd
      | @step ms1 es1 tr1 hrun hprog _ _ ih_int _ =>
        refine .step hrun ?_ ?_
        · obtain ⟨ms', ⟨tid, hst⟩⟩ := (mtOpenStep_quiet_exists_iff prog ms1 es1).mp hprog
          exact ⟨tid, ms', hst⟩
        · intro tid ms2 hst
          have ih1 := ih_int tid ms2 hst
          rw [mtAppendIoTrace_eq_mtWithIoTrace] at ih1
          have hlift : ∀ {s : MtState} {t : List Effect},
              MtStepReachesTrace prog done s t → ∀ io,
                MtStepReachesTrace prog done (mtWithIoTrace s io) t := by
            intro s t hr
            induction hr with
            | @here s0 t0 hd0 =>
              intro io
              exact .here ((hdone t0 s0 io).mpr hd0)
            | @step s0 t0 hr0 hp0 _ ih0 =>
              intro io
              refine .step hr0 ?_ ?_
              · obtain ⟨tid0, s1, hst0⟩ := hp0
                exact ⟨tid0, mtWithIoTrace s1 io, mtStep_mtWithIoTrace hst0 io⟩
              · intro tid0 s1' hst0'
                obtain ⟨s1, hst0, rfl⟩ := mtStep_mtWithIoTrace_iff.mp hst0'
                rw [mtStepEffects_mtWithIoTrace]
                exact ih0 tid0 s1 hst0 io
          have h2 := hlift ih1 ms2.shared.ioTrace
          rw [mtWithIoTrace_idem, mtWithIoTrace_self] at h2
          exact h2
    exact hgen (ms, es) tr h
  · intro h
    have hgen : ∀ s t, MtStepReachesTrace prog done s t →
        ∀ io (es0 : AsmCore.EnvModel.quiet.EnvState),
          MtOpenStepReachesTrace prog AsmCore.EnvModel.quiet (fun q u => done q.1 u) (mtWithIoTrace s io, es0) t := by
      intro s t hr
      induction hr with
      | @here s0 t0 hd0 =>
        intro io es0
        exact .here ((hdone t0 s0 io).mpr hd0)
      | @step s0 t0 hr0 hp0 _ ih0 =>
        intro io es0
        refine .step hr0 ?_ ?_ ?_
        · obtain ⟨tid0, s1, hst0⟩ := hp0
          exact (mtOpenStep_quiet_exists_iff prog (mtWithIoTrace s0 io) es0).mpr
            ⟨mtWithIoTrace s1 io, tid0, mtStep_mtWithIoTrace hst0 io⟩
        · intro tid0 s1' hst0'
          obtain ⟨s1, hst0, rfl⟩ := mtStep_mtWithIoTrace_iff.mp hst0'
          rw [mtStepEffects_mtWithIoTrace, mtAppendIoTrace_eq_mtWithIoTrace, mtWithIoTrace_idem]
          exact ih0 tid0 s1 hst0 _ _
        · intro _ _ _ hcan _
          exact False.elim hcan
    have h1 := hgen ms tr h ms.shared.ioTrace es
    rwa [mtWithIoTrace_self] at h1

/-- Exact total-correctness backward-compatibility equivalence: `ProcessRunsToWithEnv` under
    `EnvModel.quiet` coincides with closed-world `ProcessRunsTo` for any `ioTrace`-oblivious `oom`. -/
theorem processRunsToWithEnv_quiet_iff (prog : Arm64.Program) (ms0 : MtState)
    (post : ProcessOutcome → Prop)
    (oom : MtState → Prop)
    (tracePost : ProcessOutcome → List Effect → Prop)
    (hoom : IoTraceOblivious oom)
    (hmt : prog.threading = .multiThread := by rfl) :
    ProcessRunsToWithEnv prog AsmCore.EnvModel.quiet ms0
      (fun out _ => post out) (fun s _ => oom s) (fun out tr _ => tracePost out tr) ↔
      ProcessRunsTo prog ms0 post oom tracePost := by
  unfold ProcessRunsToWithEnv ProcessRunsTo AsmCore.Process.ProcessRunsTo
  refine Iff.trans ⟨And.right, And.intro hmt⟩ ?_
  refine mtOpenStepReachesTrace_quiet_iff
    (done := fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.procStatus = .OutOfMemory ∧ oom sf))
    (fun tr ms io => ?_) ms0 () []
  exact or_congr
    (exists_congr fun out => and_congr (mtWithIoTrace_processTerminatedOutcome_iff ms io out) Iff.rfl)
    (and_congr Iff.rfl (hoom ms io))

/-- Zero-hypothesis corollary of `processRunsToWithEnv_quiet_iff` for `oom := fun _ => False`. -/
theorem processRunsToWithEnv_quiet_noOom_iff (prog : Arm64.Program) (ms0 : MtState)
    (post : ProcessOutcome → Prop)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True)
    (hmt : prog.threading = .multiThread := by rfl) :
    ProcessRunsToWithEnv prog .quiet ms0
      (fun out _ => post out) (fun _ _ => False) (fun out tr _ => tracePost out tr) ↔
      ProcessRunsTo prog ms0 post (fun _ => False) tracePost :=
  processRunsToWithEnv_quiet_iff prog ms0 post (fun _ => False) tracePost
    (ioTraceOblivious_const False) hmt

/-- Zero-hypothesis corollary of `processRunsToWithEnv_quiet_iff` for `oom := fun _ => True`. -/
theorem processRunsToWithEnv_quiet_oomAllowed_iff (prog : Arm64.Program) (ms0 : MtState)
    (post : ProcessOutcome → Prop)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True)
    (hmt : prog.threading = .multiThread := by rfl) :
    ProcessRunsToWithEnv prog .quiet ms0
      (fun out _ => post out) (fun _ _ => True) (fun out tr _ => tracePost out tr) ↔
      ProcessRunsTo prog ms0 post (fun _ => True) tracePost :=
  processRunsToWithEnv_quiet_iff prog ms0 post (fun _ => True) tracePost
    (ioTraceOblivious_const True) hmt

/-- Exact partial-correctness backward-compatibility equivalence: `ProcessPartialRunsToWithEnv`
    under `EnvModel.quiet` coincides with closed-world `ProcessPartialRunsTo` for any
    `ioTrace`-oblivious `oom` and `always`. -/
theorem processPartialRunsToWithEnv_quiet_iff (prog : Arm64.Program) (ms0 : MtState)
    (post : ProcessOutcome → Prop)
    (oom : MtState → Prop)
    (tracePost : ProcessOutcome → List Effect → Prop)
    (always : MtState → List Effect → Prop)
    (hoom : IoTraceOblivious oom)
    (halways : ∀ tr, IoTraceOblivious (fun s => always s tr))
    (hmt : prog.threading = .multiThread := by rfl) :
    ProcessPartialRunsToWithEnv prog .quiet ms0
      (fun out _ => post out) (fun s _ => oom s)
      (fun out tr _ => tracePost out tr) (fun s tr _ => always s tr) ↔
      ProcessPartialRunsTo prog ms0 post oom tracePost always := by
  unfold ProcessPartialRunsToWithEnv ProcessPartialRunsTo AsmCore.Process.ProcessPartialRunsTo
  refine Iff.trans ⟨And.right, And.intro hmt⟩ ?_
  constructor
  · intro h s' tr hsteps
    obtain ⟨io', hopen⟩ := mtStepsTrace_to_mtOpenStepsTrace_quiet hsteps ms0.shared.ioTrace
    rw [mtWithIoTrace_self] at hopen
    obtain ⟨halw, hdisj⟩ := h (mtWithIoTrace s' io', ()) tr hopen
    refine ⟨(halways tr s' io').mp halw, ?_⟩
    rcases hdisj with ⟨out, hterm, hp, htp⟩ | ⟨hoomSt, hoomP⟩ | ⟨hrun, hprog⟩
    · exact Or.inl ⟨out, (mtWithIoTrace_processTerminatedOutcome_iff s' io' out).mp hterm, hp, htp⟩
    · exact Or.inr (Or.inl ⟨hoomSt, (hoom s' io').mp hoomP⟩)
    · obtain ⟨s'', ⟨tid, hst⟩⟩ := (mtOpenStep_quiet_exists_iff prog (mtWithIoTrace s' io') ()).mp hprog
      obtain ⟨s0'', hst0, _⟩ := mtStep_mtWithIoTrace_iff.mp hst
      exact Or.inr (Or.inr ⟨hrun, s0'', tid, hst0⟩)
  · intro h p' tr hopen
    have hsteps := mtOpenStepsTrace_quiet_to_mtStepsTrace hopen
    obtain ⟨halw, hdisj⟩ := h (mtWithIoTrace p'.1 ms0.shared.ioTrace) tr hsteps
    refine ⟨(halways tr p'.1 ms0.shared.ioTrace).mp halw, ?_⟩
    rcases hdisj with ⟨out, hterm, hp, htp⟩ | ⟨hoomSt, hoomP⟩ | ⟨hrun, s'', tid, hst⟩
    · exact Or.inl ⟨out, (mtWithIoTrace_processTerminatedOutcome_iff p'.1 ms0.shared.ioTrace out).mp hterm, hp, htp⟩
    · exact Or.inr (Or.inl ⟨hoomSt, (hoom p'.1 ms0.shared.ioTrace).mp hoomP⟩)
    · have hst' : MtStep prog p'.1 tid (mtWithIoTrace s'' p'.1.shared.ioTrace) := by
        simpa [mtWithIoTrace_idem, mtWithIoTrace_self] using mtStep_mtWithIoTrace hst p'.1.shared.ioTrace
      exact Or.inr (Or.inr ⟨hrun,
        (mtOpenStep_quiet_exists_iff prog p'.1 p'.2).mpr ⟨_, tid, hst'⟩⟩)

/-- Whole-binary total-correctness backward-compatibility equivalence under `EnvModel.quiet`,
    universally quantified over `cpuPre : CpuProfile → Prop` (default `CpuProfile.Valid`). -/
theorem elfRunsToWithEnv_quiet_iff (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → MtState → Prop)
    (prog : Arm64.Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid)
    (hoom : ∀ inputs, IoTraceOblivious (oom inputs))
    (hmt : prog.threading = .multiThread := by rfl) :
    ElfRunsToWithEnv elfBytes .quiet pre
      (fun inputs out _ => post inputs out)
      (fun inputs s _ => oom inputs s)
      prog
      (fun inputs out tr _ => tracePost inputs out tr)
      cpuPre ↔
    ElfRunsTo elfBytes pre post oom prog tracePost cpuPre := by
  unfold ElfRunsToWithEnv ElfRunsTo
  refine Iff.trans ⟨And.right, And.intro hmt⟩ ?_
  refine exists_congr fun img => and_congr Iff.rfl ?_
  refine forall_congr' fun cpu => imp_congr_right fun _ => ?_
  refine forall_congr' fun inputs => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  refine exists_congr fun s0 => and_congr Iff.rfl ?_
  exact processRunsToWithEnv_quiet_iff prog (MtState.ofSingle s0)
    (post inputs) (oom inputs) (tracePost inputs) (hoom inputs) hmt

/-- Zero-hypothesis corollary of `elfRunsToWithEnv_quiet_iff` for `oom := fun _ _ => False`. -/
theorem elfRunsToWithEnv_quiet_noOom_iff (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (prog : Arm64.Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid)
    (hmt : prog.threading = .multiThread := by rfl) :
    ElfRunsToWithEnv elfBytes .quiet pre
      (fun inputs out _ => post inputs out)
      (fun _ _ _ => False)
      prog
      (fun inputs out tr _ => tracePost inputs out tr)
      cpuPre ↔
    ElfRunsTo elfBytes pre post (fun _ _ => False) prog tracePost cpuPre :=
  elfRunsToWithEnv_quiet_iff elfBytes pre post (fun _ _ => False) prog tracePost cpuPre
    (fun _ => ioTraceOblivious_const False) hmt

/-- Zero-hypothesis corollary of `elfRunsToWithEnv_quiet_iff` for `oom := fun _ _ => True`. -/
theorem elfRunsToWithEnv_quiet_oomAllowed_iff (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (prog : Arm64.Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid)
    (hmt : prog.threading = .multiThread := by rfl) :
    ElfRunsToWithEnv elfBytes .quiet pre
      (fun inputs out _ => post inputs out)
      (fun _ _ _ => True)
      prog
      (fun inputs out tr _ => tracePost inputs out tr)
      cpuPre ↔
    ElfRunsTo elfBytes pre post (fun _ _ => True) prog tracePost cpuPre :=
  elfRunsToWithEnv_quiet_iff elfBytes pre post (fun _ _ => True) prog tracePost cpuPre
    (fun _ => ioTraceOblivious_const True) hmt

/-- Whole-binary partial-correctness backward-compatibility equivalence under `EnvModel.quiet`,
    universally quantified over `cpuPre : CpuProfile → Prop` (default `CpuProfile.Valid`). -/
theorem elfPartialRunsToWithEnv_quiet_iff (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → MtState → Prop)
    (prog : Arm64.Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (always : ProcessInputs → MtState → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid)
    (hoom : ∀ inputs, IoTraceOblivious (oom inputs))
    (halways : ∀ inputs tr, IoTraceOblivious (fun s => always inputs s tr))
    (hmt : prog.threading = .multiThread := by rfl) :
    ElfPartialRunsToWithEnv elfBytes .quiet pre
      (fun inputs out _ => post inputs out)
      (fun inputs s _ => oom inputs s)
      prog
      (fun inputs out tr _ => tracePost inputs out tr)
      (fun inputs s tr _ => always inputs s tr)
      cpuPre ↔
    ElfPartialRunsTo elfBytes pre post oom prog tracePost always cpuPre := by
  unfold ElfPartialRunsToWithEnv ElfPartialRunsTo
  refine Iff.trans ⟨And.right, And.intro hmt⟩ ?_
  refine exists_congr fun img => and_congr Iff.rfl ?_
  refine forall_congr' fun cpu => imp_congr_right fun _ => ?_
  refine forall_congr' fun inputs => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  refine exists_congr fun s0 => and_congr Iff.rfl ?_
  exact processPartialRunsToWithEnv_quiet_iff prog (MtState.ofSingle s0)
    (post inputs) (oom inputs) (tracePost inputs) (always inputs) (hoom inputs) (halways inputs) hmt

/-- Zero-hypothesis corollary of `elfPartialRunsToWithEnv_quiet_iff` for `oom := False` and
    `always := True`. -/
theorem elfPartialRunsToWithEnv_quiet_noOom_iff (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (prog : Arm64.Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid)
    (hmt : prog.threading = .multiThread := by rfl) :
    ElfPartialRunsToWithEnv elfBytes .quiet pre
      (fun inputs out _ => post inputs out)
      (fun _ _ _ => False)
      prog
      (fun inputs out tr _ => tracePost inputs out tr)
      (fun _ _ _ _ => True)
      cpuPre ↔
    ElfPartialRunsTo elfBytes pre post (fun _ _ => False) prog tracePost (fun _ _ _ => True) cpuPre :=
  elfPartialRunsToWithEnv_quiet_iff elfBytes pre post (fun _ _ => False) prog tracePost
    (fun _ _ _ => True) cpuPre
    (fun _ => ioTraceOblivious_const False)
    (fun _ _ => ioTraceOblivious_const True) hmt

/-! ## 3. Reactive `MtEnvStep` Injection & `EnvModel` Combinator Lemmas -/

/-- Exact characterization of process-directed signal injection (`MtEnvStep (.extSignal sig none)`):
    requires a running process and standard POSIX signal `1..31`, sets `sigMaskBit sig` in
    `ms.shared.sharedSigPending`, and appends the event to `ioTrace`. -/
theorem mtEnvStep_sendSig_sets_sharedSigPending {sig : BitVec 32} {ms ms' : MtState} :
    MtEnvStep (.extSignal sig none) ms ms' ↔
      ms.shared.groupExit = none ∧
      isStdSig sig = true ∧
      ms' = { ms with
        shared := { ms.shared with
          sharedSigPending := ms.shared.sharedSigPending ||| sigMaskBit sig
          ioTrace := ms.shared.ioTrace ++ [.extSignal sig none] } } :=
  Iff.rfl

/-- Exact characterization of thread-directed signal injection
    (`MtEnvStep (.extSignal sig (some targetTid))`): requires a running process, standard POSIX
    signal `1..31`, and a live `.Running` thread `targetTid`, setting `sigMaskBit sig` in
    `tts.sigPending` and appending the event to `ioTrace`. -/
theorem mtEnvStep_sendThreadSig_sets_sigPending {sig : BitVec 32} {targetTid : Tid}
    {ms ms' : MtState} :
    MtEnvStep (.extSignal sig (some targetTid)) ms ms' ↔
      ms.shared.groupExit = none ∧
      isStdSig sig = true ∧
      ∃ tts, ms.threads targetTid = some tts ∧ tts.status = .Running ∧
        ms' = ({ ms with
          shared := { ms.shared with
            ioTrace := ms.shared.ioTrace ++ [ExtEvent.extSignal sig (some targetTid)] } }).setThread
          targetTid { tts with sigPending := tts.sigPending ||| sigMaskBit sig } :=
  Iff.rfl

/-- Exact characterization of logical monotonic-clock advance (`MtEnvStep (.extTick deltaNs)`):
    advances `ms.shared.monoNs` from `none` to `some deltaNs` or from `some ns` to
    `some (ns + deltaNs)` and appends `.extTick deltaNs` to `ioTrace`. -/
theorem mtEnvStep_extTick_advances_monoNs {deltaNs : Nat} {ms ms' : MtState} :
    MtEnvStep (.extTick deltaNs) ms ms' ↔
      ms.shared.groupExit = none ∧
      ms' = { ms with
        shared := { ms.shared with
          monoNs := some (ms.shared.monoNs.getD 0 + deltaNs)
          ioTrace := ms.shared.ioTrace ++ [.extTick deltaNs] } } :=
  Iff.rfl

/-- Every `MtEnvStep (.extTick deltaNs)` leaves `monoNs` monotonically non-decreasing. -/
theorem mtEnvStep_extTick_monoNs_le {deltaNs : Nat} {ms ms' : MtState}
    (h : MtEnvStep (.extTick deltaNs) ms ms') :
    ms.shared.monoNs.getD 0 ≤ ms'.shared.monoNs.getD 0 := by
  obtain ⟨_, rfl⟩ := h
  exact Nat.le_add_right _ _

/-- Every `MtEnvStep` preserves memory, `groupExit`, `cpu`, and `procStatus`. -/
theorem mtEnvStep_preserves_core {ev : ExtEvent} {ms ms' : MtState}
    (h : MtEnvStep ev ms ms') :
    ms'.shared.mem = ms.shared.mem ∧
    ms'.shared.groupExit = none ∧
    ms'.shared.cpu = ms.shared.cpu ∧
    ms'.procStatus = .Running := by
  rcases h with ⟨hge, hbody⟩
  cases ev with
  | extSignal sig target =>
    cases target with
    | none =>
      rcases hbody with ⟨_, rfl⟩
      exact ⟨rfl, hge, rfl, by simp [MtState.procStatus, SharedLinuxState.procStatus, hge]⟩
    | some tid =>
      rcases hbody with ⟨_, _, _, _, rfl⟩
      exact ⟨rfl, hge, rfl, by simp [MtState.procStatus, SharedLinuxState.procStatus, MtState.setThread, hge]⟩
  | extTick deltaNs =>
    subst hbody
    exact ⟨rfl, hge, rfl, by simp [MtState.procStatus, SharedLinuxState.procStatus, hge]⟩
  | outWrite _ _ | outNetSend _ _ | outExit _ | extStdin _ _ | extPipeIn _ _ _ | extNetRecv _ _ _ =>
    exact False.elim hbody

/-- Exact `canInject` characterization for `AsmCore.EnvModel.arbitraryTime`. -/
theorem envModel_arbitraryTime_canInject_iff (es es' : Unit) (io : List ExtEvent) (ev : ExtEvent) :
    AsmCore.EnvModel.arbitraryTime.canInject es io ev es' ↔ ∃ d : Nat, ev = .extTick d :=
  Iff.rfl

/-- Exact `canInject` characterization for `AsmCore.EnvModel.signalOnce`. -/
theorem envModel_signalOnce_canInject_iff (sig : BitVec 32) (target : Option Nat)
    (sent sent' : Bool) (io : List ExtEvent) (ev : ExtEvent) :
    (AsmCore.EnvModel.signalOnce sig target).canInject sent io ev sent' ↔
      sent = false ∧ ev = .extSignal sig target ∧ sent' = true :=
  Iff.rfl

/-- Once `AsmCore.EnvModel.signalOnce` has fired (`sent = true`), no further external injections are
    possible. -/
theorem envModel_signalOnce_done_not_canInject (sig : BitVec 32) (target : Option Nat)
    (sent' : Bool) (io : List ExtEvent) (ev : ExtEvent) :
    ¬ (AsmCore.EnvModel.signalOnce sig target).canInject true io ev sent' :=
  fun h => by cases h.1

/-- Once `AsmCore.EnvModel.signalOnce` has fired (`sent = true`), every `MtOpenStep` is an internal step
    keeping `sent' = true`. -/
theorem mtOpenStep_signalOnce_done_iff (prog : Arm64.Program) (sig : BitVec 32)
    (target : Option Nat) (ms ms' : MtState) (sent' : Bool) :
    MtOpenStep prog (AsmCore.EnvModel.signalOnce sig target) (ms, true) (ms', sent') ↔
      (∃ ms₀', MtStepU prog ms ms₀' ∧ ms' = mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀')) ∧
      sent' = true := by
  have happ : ∀ (evs : List ExtEvent),
      (AsmCore.EnvModel.signalOnce sig target).applyOutputs true evs = true := by
    intro evs; induction evs with | nil => rfl | cons _ _ ih => exact ih
  constructor
  · intro h
    cases h with
    | internal hstep =>
      exact ⟨⟨_, ⟨_, hstep⟩, rfl⟩, happ _⟩
    | external _ hcan _ =>
      exact False.elim (envModel_signalOnce_done_not_canInject sig target _ _ _ hcan)
  · rintro ⟨⟨ms₀', ⟨tid, hstep⟩, rfl⟩, rfl⟩
    have hraw : MtOpenStep prog (AsmCore.EnvModel.signalOnce sig target) (ms, true)
        (mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀'),
         (AsmCore.EnvModel.signalOnce sig target).applyOutputs true (mtStepExtOutputs ms ms₀')) :=
      MtOpenStep.internal hstep
    rwa [happ] at hraw

/-- Exact `canInject` characterization for causal `AsmCore.EnvModel.signalOnceAfter`. -/
theorem envModel_signalOnceAfter_canInject_iff (stream : OutputStream) (needle : List (BitVec 8))
    (sig : BitVec 32) (target : Option Nat)
    (sent sent' : Bool) (io : List ExtEvent) (ev : ExtEvent) :
    (AsmCore.EnvModel.signalOnceAfter stream needle sig target).canInject sent io ev sent' ↔
      sent = false ∧
      ExtEvent.containsBytes (ExtEvent.ioTraceStreamBytes stream io) needle = true ∧
      ev = .extSignal sig target ∧
      sent' = true :=
  Iff.rfl

/-- Once `AsmCore.EnvModel.signalOnceAfter` has fired (`sent = true`), no further external injections are
    possible. -/
theorem envModel_signalOnceAfter_done_not_canInject (stream : OutputStream)
    (needle : List (BitVec 8)) (sig : BitVec 32) (target : Option Nat)
    (sent' : Bool) (io : List ExtEvent) (ev : ExtEvent) :
    ¬ (AsmCore.EnvModel.signalOnceAfter stream needle sig target).canInject true io ev sent' :=
  fun h => by cases h.1

/-- An exhausted `AsmCore.EnvModel.signalSchedule` (`rem = []`) permits no further external injections. -/
theorem envModel_signalSchedule_nil_not_canInject (sigs rem' : List (BitVec 32 × Option Nat))
    (io : List ExtEvent) (ev : ExtEvent) :
    ¬ (AsmCore.EnvModel.signalSchedule sigs).canInject [] io ev rem' :=
  fun h => h

/-- Exact `canInject` characterization for a non-empty `AsmCore.EnvModel.signalSchedule`. -/
theorem envModel_signalSchedule_cons_canInject_iff (sigs : List (BitVec 32 × Option Nat))
    (sig : BitVec 32) (target : Option Nat) (rest rem' : List (BitVec 32 × Option Nat))
    (io : List ExtEvent) (ev : ExtEvent) :
    (AsmCore.EnvModel.signalSchedule sigs).canInject ((sig, target) :: rest) io ev rem' ↔
      ev = .extSignal sig target ∧ rem' = rest :=
  Iff.rfl

/-- Once a `signalSchedule` reaches `[]`, every `MtOpenStep` is an internal step keeping `rem' = []`. -/
theorem mtOpenStep_signalSchedule_nil_iff (prog : Arm64.Program)
    (sigs : List (BitVec 32 × Option Nat)) (ms ms' : MtState)
    (rem' : List (BitVec 32 × Option Nat)) :
    MtOpenStep prog (AsmCore.EnvModel.signalSchedule sigs) (ms, []) (ms', rem') ↔
      (∃ ms₀', MtStepU prog ms ms₀' ∧ ms' = mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀')) ∧
      rem' = [] := by
  have happ : ∀ (evs : List ExtEvent),
      (AsmCore.EnvModel.signalSchedule sigs).applyOutputs [] evs = [] := by
    intro evs; induction evs with | nil => rfl | cons _ _ ih => exact ih
  constructor
  · intro h
    cases h with
    | internal hstep =>
      exact ⟨⟨_, ⟨_, hstep⟩, rfl⟩, happ _⟩
    | external _ hcan _ =>
      exact False.elim hcan
  · rintro ⟨⟨ms₀', ⟨tid, hstep⟩, rfl⟩, rfl⟩
    have hraw : MtOpenStep prog (AsmCore.EnvModel.signalSchedule sigs) (ms, [])
        (mtAppendIoTrace ms₀' (mtStepExtOutputs ms ms₀'),
         (AsmCore.EnvModel.signalSchedule sigs).applyOutputs [] (mtStepExtOutputs ms ms₀')) :=
      MtOpenStep.internal hstep
    rwa [happ] at hraw

end ProofLib.Arm64.Concurrent.Lib
