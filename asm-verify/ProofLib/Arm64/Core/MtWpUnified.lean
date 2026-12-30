/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtInvariants
public import ProofLib.Arm64.Core.MtWorldBridge
public import Arm64.Trusted.Process
public import Iris.Algebra.OFE
import ProofLib.Core.ModelCore
import ProofLib.Arm64.Core.Model
import Iris.BI.DerivedLaws
import Iris.Instances.UPred.Instance

/-!
# Unified Mode-Parameterized Iris-ARM64 CPS Weakest Precondition (`ProofLib.Core.MtWpUnified`)

- **Layer / Role**: Internal unified Iris WP core (`ProofLib:Core`, untrusted).
- **Purpose**: Defines the unified mode-parameterized (`WpMode ::= tot | div`) Iris-ARM64 CPS
  weakest precondition polymorphic over user cameras `{Extra : Nat → Iris.GFunctor}`:
  1. Mode modalities `laterMode` (`id` / `▷`) and `lcMode` (`emp` / `£ 1`), with zero-duplication
     lifting (`wpStepMode_tot_to_div`, `twpGen_to_wpGen`, `twp_to_wp`).
  2. Unified machine state invariant `MtStateInterpU` coupling `ownMtStateAuth ms`,
     `ownSpawnAuth (mtIsMultiThreaded ms)`, `∃ rem, ownTraceChanAuth tr rem`, `MtStateWfU ms`,
     first-class `TermOutcome` postcondition `Φ_exit`, and `blockedRegsPoolU`.
  3. Total-correctness `twpGen` (Knaster–Tarski LFP of `wpPreMode .tot`) and partial-correctness
     `wpGen` (Banach GFP via `Iris.fixpoint` of contractive `wpPreMode .div`), plus `wpMode`,
     `twp`, `wp`, structural rules (`wpMode_fupd`, `bupd_wpMode`, `wpMode_mask_mono`,
     `wpStepMode_inv_timeless`, `wpStepMode_inv_lc`, `wpMode_loeb` / `wp_loeb`).
  4. Explicit-`tid` resource aliases (`regsOwnAt`, `tpidrOwnAt`, `isMainThreadAt`) and core
     stepping/discard rules (`wpStepMode_pure_gen`, `wpStepMode_exit_group_gen`,
     `wpStepMode_oom_gen`, `wpStepMode_clone_first`, `wpStepMode_st_discard`,
     `wpStepMode_tpidr_discard`, `wpStepMode_dit_discard`) proved once on `.tot` and lifted to
     both `twp` and `wp`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

/-! ## 1. `WpMode` & Mode Modalities -/

/-- Weakest-precondition termination mode:
    - `.tot`: total-correctness LFP (`twp`), zero step-index later (`id`) and zero later credits.
    - `.div`: partial-correctness GFP (`wp`), guarded by `▷` and minting `£ 1` per step. -/
inductive WpMode where
  | tot
  | div
  deriving DecidableEq, Repr

/-- Mode-indexed later modality: identity in `.tot`, Iris `▷` in `.div`. -/
def laterMode {Extra : Nat → Iris.GFunctor} : WpMode → MtIPropFor Extra → MtIPropFor Extra
  | .tot, P => P
  | .div, P => iprop(▷ P)

/-- Mode-indexed later-credit supply: `emp` in `.tot`, `£ 1` in `.div`. -/
def lcMode {Extra : Nat → Iris.GFunctor} : WpMode → MtIPropFor Extra
  | .tot => iprop(emp)
  | .div => iprop(£ 1)

@[simp] theorem laterMode_tot {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) :
    laterMode .tot P = P := by rfl

@[simp] theorem laterMode_div {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) :
    laterMode .div P = iprop(▷ P) := by rfl

@[simp] theorem lcMode_tot {Extra : Nat → Iris.GFunctor} :
    lcMode (Extra := Extra) .tot = iprop(emp) := by rfl

@[simp] theorem lcMode_div {Extra : Nat → Iris.GFunctor} :
    lcMode (Extra := Extra) .div = iprop(£ 1) := by rfl

theorem laterMode_mono {Extra : Nat → Iris.GFunctor} {m : WpMode} {P Q : MtIPropFor Extra}
    (h : P ⊢ Q) : laterMode m P ⊢ laterMode m Q := by
  cases m with
  | tot => exact h
  | div => exact Iris.BI.later_mono h

instance laterMode_ne {Extra : Nat → Iris.GFunctor} (m : WpMode) :
    OFE.NonExpansive (laterMode (Extra := Extra) m) where
  ne {n P Q} h := by
    cases m with
    | tot => exact h
    | div => exact Iris.BI.later_ne.ne h

theorem laterMode_tot_to_div {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    laterMode .tot P ⊢ laterMode .div P :=
  Iris.BI.later_intro

theorem laterMode_intro {Extra : Nat → Iris.GFunctor} {m : WpMode} {P : MtIPropFor Extra} :
    P ⊢ laterMode m P := by
  cases m with
  | tot => exact .rfl
  | div => exact Iris.BI.later_intro

theorem laterMode_sep {Extra : Nat → Iris.GFunctor} {m : WpMode} {P Q : MtIPropFor Extra} :
    iprop(laterMode m P ∗ laterMode m Q) ⊢ laterMode m iprop(P ∗ Q) := by
  cases m with
  | tot => exact .rfl
  | div => exact Iris.BI.later_sep.mpr

theorem lcMode_div_to_tot {Extra : Nat → Iris.GFunctor} :
    lcMode (Extra := Extra) .div ⊢ lcMode .tot :=
  Iris.BI.affine

/-! ### Polymorphic BI Helpers -/

theorem mtU_sep_pure_elim_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans
    (Iris.BI.pure_elim_left h)

theorem mtU_sep_pure_intro_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ) (hPQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro h) hPQ)

theorem mtU_sep_pure_intro_r {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ) (hPQ : P ⊢ Q) : P ⊢ iprop(Q ∗ ⌜φ⌝) :=
  (mtU_sep_pure_intro_l h hPQ).trans Iris.BI.sep_comm.mp

theorem mtU_loeb {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra}
    (h : iprop(▷ P) ⊢ P) : (iprop(emp) : MtIPropFor Extra) ⊢ P :=
  (Iris.BI.imp_intro (Iris.BI.and_elim_r.trans h)).trans Iris.BI.loeb

theorem mtU_loeb_pers {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra}
    (h : iprop(▷ □ P) ⊢ P) : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(□ P) :=
  mtU_loeb (Iris.BI.intuitionistically_intro h)

private theorem swap3U {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop((A ∗ B) ∗ C) ⊢ iprop((A ∗ C) ∗ B) :=
  Iris.BI.sep_assoc.mp.trans
    ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)

private theorem coPset_empty_subsetU (E : CoPset) : (∅ : CoPset) ⊆ E :=
  fun _ h => False.elim (CoPset.mem_empty h)

private theorem fupd_empty_mask_introU {Extra : Nat → Iris.GFunctor} {E : CoPset}
    {P : MtIPropFor Extra} : P ⊢ iprop(|={E, ∅}=> P) :=
  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
    (fupd_mask_subseteq (E1 := E) (E2 := ∅) (coPset_empty_subsetU E)) .rfl)).trans
    (fupd_frame_r.trans (fupd_mono Iris.BI.sep_elim_right))

private theorem assert_pure_mtU {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} {φ : Prop}
    (h : P ⊢ (⌜φ⌝ : MtIPropFor Extra)) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.and_intro h .rfl).trans
    (Iris.BI.pure_elim_left fun hφ => mtU_sep_pure_intro_l hφ .rfl)

private theorem bupd_frame_lU {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} :
    iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))

private theorem bupd_sepU {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} :
    iprop((|==> P) ∗ (|==> Q)) ⊢ |==> iprop(P ∗ Q) :=
  (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono bupd_frame_lU)).trans Iris.BIUpdate.trans

private theorem sep_exists_elim_lU {Extra : Nat → Iris.GFunctor} {α : Type _}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ a, iprop(Φ a ∗ P) ⊢ Q) : iprop((∃ a, Φ a) ∗ P) ⊢ Q :=
  (Iris.BI.sep_mono (Iris.BI.exists_elim fun a => Iris.BI.wand_intro (h a)) .rfl).trans
    (Iris.BI.wand_elim .rfl)

private theorem sep_swU {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop(A ∗ B ∗ C) ⊢ iprop(B ∗ A ∗ C) :=
  Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)

private theorem sep_pull2U {Extra : Nat → Iris.GFunctor} {A B C D : MtIPropFor Extra} :
    iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
  Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl sep_swU).trans Iris.BI.sep_assoc.mpr)

private theorem sep_or_distrib_lU {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop((A ∨ B) ∗ C) ⊢ iprop((A ∗ C) ∨ (B ∗ C)) :=
  (Iris.BI.sep_mono (Iris.BI.or_elim (Iris.BI.wand_intro Iris.BI.or_intro_l)
    (Iris.BI.wand_intro Iris.BI.or_intro_r)) .rfl).trans (Iris.BI.wand_elim .rfl)

/-! ## 2. Unified Machine State Invariant (`MtStateInterpU`) -/

/-- Whether the process has spawned at least one worker thread (`nextTid > mainTid + 1 = 2`). -/
@[expose] def mtIsMultiThreaded (ms : GhostMtState) : Bool :=
  decide (ms.nextTid > mainTid + 1)

/-- OS thread ID of logical thread `lt` iff `lt` is currently live (`.Running`).
    Excludes exited logical threads so OS TID reuse by a later `SYS_clone` cannot alias an exited
    logical thread's step obligation. -/
@[expose] def liveOsTid (g : GhostMtState) (lt : Tid) : Option Tid :=
  match g.lthreads lt with
  | some (os, ts) => if ts.status == .Running then some os else none
  | none => none

private theorem execStatus_beq_running_iff (s : ExecStatus) :
    (s == .Running) = true ↔ s = .Running := by
  cases s with
  | Running => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | Halted => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | Exited _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | Signaled _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | Panicked => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | OutOfMemory => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | Exception _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

theorem liveOsTid_eq_some_iff (g : GhostMtState) (lt os : Tid) :
    liveOsTid g lt = some os ↔ ∃ ts, g.lthreads lt = some (os, ts) ∧ ts.status = .Running := by
  unfold liveOsTid
  cases h : g.lthreads lt with
  | none => simp
  | some p =>
    rcases p with ⟨o, ts⟩
    by_cases hrun : ts.status = .Running
    · have hbeq : (ts.status == .Running) = true := (execStatus_beq_running_iff ts.status).mpr hrun
      simp only [hbeq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro ho; exact ⟨ts, ⟨ho, rfl⟩, hrun⟩
      · rintro ⟨_, ⟨ho, _⟩, _⟩; exact ho
    · have hbeq : (ts.status == .Running) = false :=
        Bool.eq_false_iff.mpr fun hc => hrun ((execStatus_beq_running_iff ts.status).mp hc)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro hc; cases hc
      · rintro ⟨ts', ⟨_, hts'⟩, hr'⟩; subst hts'; exact absurd hr' hrun

theorem liveOsTid_of_lthreads {g : GhostMtState} {lt os : Tid} {ts : ThreadState}
    (hl : g.lthreads lt = some (os, ts)) (hrun : ts.status = .Running) :
    liveOsTid g lt = some os :=
  (liveOsTid_eq_some_iff g lt os).mpr ⟨ts, hl, hrun⟩

theorem liveOsTid_none_of_threads_none {g : GhostMtState} {lt : Tid}
    (ht : g.threads lt = none) : liveOsTid g lt = none := by
  have hl : g.lthreads lt = none := (GhostMtState.threads_eq_none_iff g lt).mp ht
  simp [liveOsTid, hl]

theorem liveOsTid_none_of_not_running {g : GhostMtState} {lt : Tid} {ts : ThreadState}
    (ht : g.threads lt = some ts) (hrun : ts.status ≠ .Running) : liveOsTid g lt = none := by
  obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff g lt ts).mp ht
  have hbeq : (ts.status == .Running) = false :=
    Bool.eq_false_iff.mpr fun hc => hrun ((execStatus_beq_running_iff ts.status).mp hc)
  simp [liveOsTid, hl, hbeq]

/-- Allowed ghost-state evolution of non-stepping logical threads across a single atomic step
    by logical thread `tid`:
    - `nextTid` either stays unchanged or increments by 1 (on `SYS_clone`), and
    - for every pre-existing sibling logical thread `t ≠ tid` with `t < ms.nextTid`, either:
      1. its `ThreadState` is unchanged,
      2. only its `exclMon` was invalidated by a store,
      3. it was woken from `FUTEX_WAIT` (`X0 := 0`, `PC += 4`, `futexWait := none`, `exclMon := none`), or
      4. it was requeued between futex wait queues (`futexWait := some uaddr2`). -/
@[expose] def GhostMtStepRel (ms ms' : GhostMtState) (tid : Tid) : Prop :=
  (ms'.nextTid = ms.nextTid ∨ ms'.nextTid = ms.nextTid + 1) ∧
  ∀ t, t ≠ tid → t < ms.nextTid →
    ms'.threads t = ms.threads t ∨
    (∃ m1 m2, ms'.threads t = (ms.threads t).map (ThreadState.invalidateExclMonIfChanged m1 m2)) ∨
    (∃ ts sve', ms.threads t = some ts ∧ ts.status = .Running ∧ ts.futexWait.isSome ∧
      ms'.threads t = some { ts with
        regs := ts.regs.write 0#5 0#64
        pc := ts.pc + 4#64
        futexWait := none
        exclMon := none
        sve := sve' }) ∨
    (∃ ts uaddr2, ms.threads t = some ts ∧ ts.status = .Running ∧ ts.futexWait.isSome ∧
      ms'.threads t = some { ts with futexWait := some uaddr2 })

theorem ghostMtStepRel_refl (ms : GhostMtState) (tid : Tid) : GhostMtStepRel ms ms tid :=
  ⟨Or.inl rfl, fun _ _ _ => Or.inl rfl⟩

theorem ghostMtStepRel_setThread (ms : GhostMtState) (tid : Tid) (ts' : ThreadState) :
    GhostMtStepRel ms (ms.setThread tid ts') tid :=
  ⟨Or.inl rfl, fun t hne _ => Or.inl (by simp [GhostMtState.threads_setThread, hne])⟩

theorem ghostMtStepRel_applyThreadSingle (ms : GhostMtState) (tid : Tid) (ts : ThreadState)
    (s' : State) (newMon : Option ExclMonitor) (invOthers : Bool) :
    GhostMtStepRel ms (ms.applyThreadSingle tid ts s' newMon invOthers) tid := by
  refine ⟨Or.inl rfl, fun t hne _ => ?_⟩
  rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne]
  cases invOthers with
  | false => exact Or.inl rfl
  | true => exact Or.inr (Or.inl ⟨ms.shared.mem, s'.mem, rfl⟩)

theorem ghostMtStepRel_spawnChild (ms : GhostMtState) (tid : Tid) (parentTs : ThreadState)
    (childOsTid : Tid) (childTs : ThreadState) (mem1 : Memory) (didWrite : Bool) :
    GhostMtStepRel ms (ms.spawnChild tid parentTs childOsTid childTs mem1 didWrite) tid := by
  refine ⟨Or.inr rfl, fun t hne hlt => ?_⟩
  have hne_c : t ≠ ms.nextLtid := Nat.ne_of_lt hlt
  unfold GhostMtState.threads GhostMtState.spawnChild
  simp only [beq_eq_false_iff_ne.mpr hne_c, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  cases didWrite with
  | false => exact Or.inl rfl
  | true =>
    right; left
    refine ⟨ms.shared.mem, mem1, ?_⟩
    simp only [↓reduceIte, GhostMtState.invalidateOtherLMonitors, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, Option.map_map]
    cases ms.lthreads t <;> rfl

theorem ghostMtStepRel_exitThread (ms : GhostMtState) (tid : Tid) (ts' : ThreadState)
    (mem' : Memory) (didClear : Bool) (groupExit' : Option ExecStatus) :
    GhostMtStepRel ms (ms.exitThread tid ts' mem' didClear groupExit') tid := by
  refine ⟨Or.inl rfl, fun t hne _ => ?_⟩
  unfold GhostMtState.threads GhostMtState.exitThread
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  cases didClear with
  | false => exact Or.inl rfl
  | true =>
    right; left
    refine ⟨ms.shared.mem, mem', ?_⟩
    simp only [↓reduceIte, GhostMtState.invalidateOtherLMonitors, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, Option.map_map]
    cases ms.lthreads t <;> rfl

theorem ghostMtStepRel_wakeThreads {ms : GhostMtState} {tid : Tid} {parentTs : ThreadState}
    {woken : List Tid} {wokenSves : Tid → SveState}
    (hc : GhostMtState.Coupled ms)
    (hwoken : ∀ wt ∈ woken, ∃ wts, ms.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait.isSome) :
    GhostMtStepRel ms (ms.wakeThreads tid parentTs woken wokenSves) tid := by
  refine ⟨Or.inl rfl, fun t hne _ => ?_⟩
  unfold GhostMtState.threads GhostMtState.wakeThreads
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  cases hl : ms.lthreads t with
  | none => exact Or.inl rfl
  | some p =>
    rcases p with ⟨o, wts⟩
    by_cases hcond : (wts.status == .Running && decide (o ∈ woken)) = true
    · simp only [hcond, ↓reduceIte, Option.map_some]
      have hrun : wts.status = .Running :=
        (execStatus_beq_running_iff wts.status).mp ((Bool.and_eq_true _ _).mp hcond).1
      have hmem : o ∈ woken := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
      obtain ⟨wts0, hm0, _, hfw0⟩ := hwoken o hmem
      have hms_o := (hc.2.1 t o wts hl hrun).2.2
      rw [hms_o] at hm0; cases hm0
      exact Or.inr (Or.inr (Or.inl ⟨wts, wokenSves o, rfl, hrun, hfw0, rfl⟩))
    · have hf : (wts.status == .Running && decide (o ∈ woken)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      exact Or.inl trivial

/-- Well-formedness invariant maintained across all `MtStep` transitions:
    - `nextTid ≥ 2`, slot `0` is unallocated, and no slot `≥ nextTid` is allocated;
    - terminated threads (`status ≠ .Running`) are never marked blocked in `futexWait`;
    - worker threads (`t ≠ mainTid`) carry no unmodeled `clearChildTid` pointer;
    - `groupExit` never stores `some .Running`;
    - while `groupExit = none`, `mainTid` remains `.Running`;
    - `GhostMtState.Coupled ms` couples logical threads to live OS threads in `ms.ms`. -/
@[expose] def MtStateWfU (ms : GhostMtState) : Prop :=
  2 ≤ ms.nextTid ∧
  ms.threads 0 = none ∧
  (∀ t, ms.nextTid ≤ t → ms.threads t = none) ∧
  (∀ t ts, ms.threads t = some ts → ts.status ≠ .Running → ts.futexWait = none) ∧
  (∀ t ts, t ≠ mainTid → ms.threads t = some ts → ts.clearChildTid = none) ∧
  ms.shared.groupExit ≠ some .Running ∧
  (ms.shared.groupExit = none → ∃ ts, ms.threads mainTid = some ts ∧ ts.status = .Running) ∧
  GhostMtState.Coupled ms ∧
  (∀ t ts, ms.threads t = some ts → ts.sigTrampolineDepth = 0) ∧
  ms.shared.sharedSigPending = 0#64 ∧
  ms.shared.monoNs = none

theorem mtStateWfU_coupled {ms : GhostMtState} (hwf : MtStateWfU ms) :
    GhostMtState.Coupled ms :=
  hwf.2.2.2.2.2.2.2.1

theorem mtStateWfU_sigTrampolineDepth {ms : GhostMtState} {t : Tid} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hts : ms.threads t = some ts) :
    ts.sigTrampolineDepth = 0 :=
  hwf.2.2.2.2.2.2.2.2.1 t ts hts

theorem mtStateWfU_sharedSigPending {ms : GhostMtState} (hwf : MtStateWfU ms) :
    ms.shared.sharedSigPending = 0#64 :=
  hwf.2.2.2.2.2.2.2.2.2.1

theorem mtStateWfU_monoNs {ms : GhostMtState} (hwf : MtStateWfU ms) :
    ms.shared.monoNs = none :=
  hwf.2.2.2.2.2.2.2.2.2.2

theorem mtStateWfU_sigTrampolineDepth_of_os {ms : GhostMtState} {os : Tid} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hts : ms.ms.threads os = some ts) (hrun : ts.status = .Running) :
    ts.sigTrampolineDepth = 0 := by
  obtain ⟨lt, hlt⟩ := (mtStateWfU_coupled hwf).2.2.2 os ts hts hrun
  exact mtStateWfU_sigTrampolineDepth hwf (GhostMtState.threads_of_lthreads hlt)

theorem deliverableStdSigs_eq_zero_of_inv {ms : GhostMtState} {t : Tid} {ts : ThreadState}
    (hsig : MtSigStateInv ms) (hwf : MtStateWfU ms) (hts : ms.threads t = some ts) :
    deliverableStdSigs ms.ms ts = 0#64 := by
  have hsh : ms.ms.shared.sharedSigPending = 0#64 := mtStateWfU_sharedSigPending hwf
  have ⟨hmask, habrt⟩ := hsig.2 t ts hts
  have hdisj : SIGABRT_MASK &&& SIG_UNBLOCKABLE_MASK = 0#64 := by decide
  have hpend_unblock : ts.sigPending &&& SIG_UNBLOCKABLE_MASK = 0#64 := by
    have hsplit : ts.sigPending = (ts.sigPending &&& SIGABRT_MASK) ||| (ts.sigPending &&& ~~~SIGABRT_MASK) := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases (SIGABRT_MASK[i]'hi) <;> simp
    calc ts.sigPending &&& SIG_UNBLOCKABLE_MASK
        = ((ts.sigPending &&& SIGABRT_MASK) ||| (ts.sigPending &&& ~~~SIGABRT_MASK)) &&& SIG_UNBLOCKABLE_MASK := by
            rw [← hsplit]
      _ = (ts.sigPending &&& SIGABRT_MASK) &&& SIG_UNBLOCKABLE_MASK := by rw [habrt, BitVec.or_zero]
      _ = ts.sigPending &&& (SIGABRT_MASK &&& SIG_UNBLOCKABLE_MASK) := BitVec.and_assoc ..
      _ = ts.sigPending &&& 0#64 := by rw [hdisj]
      _ = 0#64 := BitVec.and_zero
  have heff : ts.sigPending &&& ~~~effectiveSigMask ts = 0#64 := by
    unfold effectiveSigMask
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (fun x : BitVec 64 => x[i]'hi) hmask
    have h2 := congrArg (fun x : BitVec 64 => x[i]'hi) hpend_unblock
    simp [BitVec.getElem_and, BitVec.getElem_not] at h1 h2 ⊢
    cases hpi : (ts.sigPending[i]'hi) <;> simp_all
  unfold deliverableStdSigs
  change ((ts.sigPending ||| ms.ms.shared.sharedSigPending) &&& ~~~effectiveSigMask ts) &&& POSIX_STD_SIG_MASK = 0#64
  rw [hsh, BitVec.or_zero, heff, BitVec.zero_and]

theorem isDeliverableSig_eq_false_of_inv {ms : GhostMtState} {t : Tid} {ts : ThreadState}
    {sig : BitVec 32} (hsig : MtSigStateInv ms) (hwf : MtStateWfU ms) (hts : ms.threads t = some ts) :
    isDeliverableSig ms.ms ts sig = false := by
  simp [isDeliverableSig, deliverableStdSigs_eq_zero_of_inv hsig hwf hts]

theorem hasDeliverableSig_eq_false_of_inv {ms : GhostMtState} {t : Tid} {ts : ThreadState}
    (hsig : MtSigStateInv ms) (hwf : MtStateWfU ms) (hts : ms.threads t = some ts) :
    hasDeliverableSig ms.ms ts = false := by
  simp [hasDeliverableSig, deliverableStdSigs_eq_zero_of_inv hsig hwf hts]

theorem isDeliverableSig_eq_false_of_os {ms : GhostMtState} {os : Tid} {ts : ThreadState}
    {sig : BitVec 32} (hsig : MtSigStateInv ms) (hwf : MtStateWfU ms)
    (hts : ms.ms.threads os = some ts) (hrun : ts.status = .Running) :
    isDeliverableSig ms.ms ts sig = false := by
  obtain ⟨lt, hlt⟩ := (mtStateWfU_coupled hwf).2.2.2 os ts hts hrun
  exact isDeliverableSig_eq_false_of_inv hsig hwf (GhostMtState.threads_of_lthreads hlt)

theorem hasDeliverableSig_eq_false_of_os {ms : GhostMtState} {os : Tid} {ts : ThreadState}
    (hsig : MtSigStateInv ms) (hwf : MtStateWfU ms)
    (hts : ms.ms.threads os = some ts) (hrun : ts.status = .Running) :
    hasDeliverableSig ms.ms ts = false := by
  obtain ⟨lt, hlt⟩ := (mtStateWfU_coupled hwf).2.2.2 os ts hts hrun
  exact hasDeliverableSig_eq_false_of_inv hsig hwf (GhostMtState.threads_of_lthreads hlt)

theorem fetchMem_ne_kernelRtSigreturn {prog : Arm64.Program} {m : Memory} {pc : BitVec 64} {inst : Instr}
    (hva : UserVaMapped m) (hfetch : prog.fetchMem m pc = some inst) :
    pc ≠ KERNEL_RT_SIGRETURN_PC := by
  unfold CpuProgram.fetchMem at hfetch
  split at hfetch
  · cases hfetch
  · split at hfetch
    · cases hfetch
    · rename_i hcan
      have hce : m.canExec pc 4 = true := by cases h : m.canExec pc 4 <;> simp_all
      have h0 := allPerm_at_offset_world hce (i := 0) (by omega)
      simp only [BitVec.add_zero] at h0
      have hmapped : (m.perm pc).mapped = true := by
        cases hp : m.perm pc <;> simp_all [Option.x, Option.mapped]
      have hlt : pc.toNat < USER_VA_LIMIT := hva pc hmapped
      intro heq
      rw [heq] at hlt
      have hk : KERNEL_RT_SIGRETURN_PC.toNat = USER_VA_LIMIT := by decide
      omega

theorem mtStateWfU_procStatus_running_iff {ms : GhostMtState} (hwf : MtStateWfU ms) :
    ms.procStatus = .Running ↔ ms.shared.groupExit = none := by
  unfold GhostMtState.procStatus MtState.procStatus SharedLinuxState.procStatus
  cases hge : ms.shared.groupExit with
  | none => simp
  | some st =>
    simp only [reduceCtorEq, iff_false]
    intro hst
    exact hwf.2.2.2.2.2.1 (by rw [hge, hst])

theorem mtStateWfU_tid_bounds {ms : GhostMtState} {t : Tid} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hts : ms.threads t = some ts) :
    mainTid ≤ t ∧ t < ms.nextTid := by
  have hne0 : t ≠ 0 := by
    intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
  have hlt : t < ms.nextTid := by
    by_cases h : t < ms.nextTid
    · exact h
    · exfalso; have hnone := hwf.2.2.1 t (Nat.le_of_not_lt h); rw [hnone] at hts; cases hts
  exact ⟨Nat.pos_of_ne_zero hne0, hlt⟩

theorem mtStateWfU_only_main_of_not_multi {ms : GhostMtState}
    (hwf : MtStateWfU ms) (hnot : mtIsMultiThreaded ms = false)
    {t : Tid} {ts : ThreadState} (hts : ms.threads t = some ts) :
    t = mainTid := by
  have ⟨hlo, hhi⟩ := mtStateWfU_tid_bounds hwf hts
  have hnext : ms.nextTid ≤ mainTid + 1 := by
    have h : ¬ (ms.nextTid > mainTid + 1) := by simpa [mtIsMultiThreaded] using hnot
    exact Nat.le_of_not_lt h
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hhi hnext)) hlo

theorem mtStateWfU_ofSingle {s : State} (hrun : s.status = .Running) :
    MtStateWfU (GhostMtState.ofSingle s) := by
  refine ⟨Nat.le_refl 2, by simp [GhostMtState.threads_ofSingle, mainTid], fun t ht => ?_,
    fun t ts hts _ => ?_, fun t ts hne hts => ?_, ?_, fun _ => ?_, GhostMtState.coupled_ofSingle s,
    fun t ts hts => ?_, rfl, rfl⟩
  · have hne : t ≠ mainTid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) ht)
    simp [GhostMtState.threads_ofSingle, hne]
  · simp only [GhostMtState.threads_ofSingle] at hts
    by_cases ht : t = mainTid
    · subst ht; simp at hts; subst hts; rfl
    · simp [ht] at hts
  · simp [GhostMtState.threads_ofSingle, hne] at hts
  · simp [GhostMtState.ofSingle, GhostMtState.shared, MtState.ofSingle, SharedState.ofSingle, hrun]
  · exact ⟨ThreadState.ofSingle s, by simp [GhostMtState.threads_ofSingle], hrun⟩
  · simp only [GhostMtState.threads_ofSingle] at hts
    by_cases ht : t = mainTid
    · subst ht; simp at hts; subst hts; rfl
    · simp [ht] at hts

theorem mtStateWfU_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    (hwf : MtStateWfU ms) (hts : ms.threads tid = some ts) (hrun : ts.status = .Running)
    (hmain : tid = mainTid → s'.status = .Running ∨ s'.status ≠ .Running)
    (hmain_run : tid = mainTid → ms.shared.groupExit = none → s'.status = .Running → True)
    (hmain_alive : tid = mainTid → (match s'.status with | .Running => ms.shared.groupExit | st => some st) = none →
      s'.status = .Running) :
    MtStateWfU (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  have _ := hmain
  have _ := hmain_run
  obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff ms tid ts).mp hts
  have hne0 : tid ≠ 0 := by
    intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
  have hlt : tid < ms.nextTid := by
    by_cases h : tid < ms.nextTid
    · exact h
    · exfalso; have hnone := hwf.2.2.1 tid (Nat.le_of_not_lt h); rw [hnone] at hts; cases hts
  refine ⟨hwf.1, ?_, fun t ht => ?_, fun t ts' hts' hne_run => ?_, fun t ts' hne hts' => ?_, ?_, fun hge' => ?_,
    GhostMtState.coupled_applyThreadSingle (mtStateWfU_coupled hwf) hl hrun,
    fun t ts' hts' => ?_,
    by change ms.shared.sharedSigPending = 0#64; exact mtStateWfU_sharedSigPending hwf,
    by change ms.shared.monoNs = none; exact mtStateWfU_monoNs hwf⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hne0.symm]
    cases invOthers <;> simp [hwf.2.1]
  · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    have hnone := hwf.2.2.1 t ht
    rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hne]
    cases invOthers <;> simp [hnone]
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'; rfl
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hwf.2.2.2.1 t ts' hts' hne_run
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, hts'_eq⟩
        subst hts'_eq
        exact hwf.2.2.2.1 t ts0 hprev hne_run
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'; exact hwf.2.2.2.2.1 t ts hne hts
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hwf.2.2.2.2.1 t ts' hne hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, hts'_eq⟩
        subst hts'_eq
        exact hwf.2.2.2.2.1 t ts0 hne hprev
  · unfold GhostMtState.shared GhostMtState.applyThreadSingle MtState.applyThreadSingle
    cases hst' : s'.status with
    | Running => exact hwf.2.2.2.2.2.1
    | _ => simp
  · have hge : ms.shared.groupExit = none := by
      unfold GhostMtState.shared GhostMtState.applyThreadSingle MtState.applyThreadSingle at hge'
      cases hst' : s'.status <;> simp [hst'] at hge'
      exact hge'
    by_cases htm : tid = mainTid
    · subst htm
      have hsrun : s'.status = .Running := hmain_alive rfl hge'
      exact ⟨_, GhostMtState.threads_applyThreadSingle_self ms mainTid ts s' newMon invOthers, hsrun⟩
    · obtain ⟨tsm, htsm, hrunm⟩ := hwf.2.2.2.2.2.2.1 hge
      rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ (Ne.symm htm)]
      cases invOthers with
      | false => exact ⟨tsm, by simp [htsm], hrunm⟩
      | true => exact ⟨tsm.invalidateExclMonIfChanged ms.shared.mem s'.mem, by simp [htsm], hrunm⟩
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'; change ts.sigTrampolineDepth = 0; exact mtStateWfU_sigTrampolineDepth hwf hts
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact mtStateWfU_sigTrampolineDepth hwf hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, hts'_eq⟩
        subst hts'_eq
        change ts0.sigTrampolineDepth = 0
        exact mtStateWfU_sigTrampolineDepth hwf hprev

theorem mtStateWfU_setThread {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    (hwf : MtStateWfU ms) (hts : ms.threads tid = some ts) (hrun : ts.status = .Running)
    (hfw : ts'.futexWait = none)
    (hcct : tid ≠ mainTid → ts'.clearChildTid = none)
    (hmain_run : tid = mainTid → ts.status = .Running → ts'.status = .Running)
    (hdep : ts'.sigTrampolineDepth = 0 := by
      first | assumption | exact mtStateWfU_sigTrampolineDepth hwf hts | (change ts.sigTrampolineDepth = 0; exact mtStateWfU_sigTrampolineDepth hwf hts) | rfl) :
    MtStateWfU (ms.setThread tid ts') := by
  obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff ms tid ts).mp hts
  have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
  have hlt : tid < ms.nextTid := by
    by_cases h : tid < ms.nextTid
    · exact h
    · exfalso; have hnone := hwf.2.2.1 tid (Nat.le_of_not_lt h); rw [hnone] at hts; cases hts
  refine ⟨hwf.1, by simp [GhostMtState.threads_setThread, hne0.symm, hwf.2.1], fun t ht => ?_,
    fun t ts0 hts0 hne_r => ?_, fun t ts0 hne hts0 => ?_, hwf.2.2.2.2.2.1, fun hge => ?_,
    GhostMtState.coupled_setThread (mtStateWfU_coupled hwf) hl hrun,
    fun t ts0 hts0 => ?_,
    by change ms.shared.sharedSigPending = 0#64; exact mtStateWfU_sharedSigPending hwf,
    by change ms.shared.monoNs = none; exact mtStateWfU_monoNs hwf⟩
  · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
    simp [GhostMtState.threads_setThread, hne, hwf.2.2.1 t ht]
  · simp only [GhostMtState.threads_setThread] at hts0
    by_cases h : (t == tid) = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at hts0; subst hts0; exact hfw
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hts0; exact hwf.2.2.2.1 t ts0 hts0 hne_r
  · simp only [GhostMtState.threads_setThread] at hts0
    by_cases h : (t == tid) = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at hts0
      have hteq : t = tid := beq_iff_eq.mp h
      subst hts0; subst hteq; exact hcct hne
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hts0
      exact hwf.2.2.2.2.1 t ts0 hne hts0
  · obtain ⟨tsm, htsm, hrunm⟩ := hwf.2.2.2.2.2.2.1 hge
    by_cases htm : tid = mainTid
    · subst htm
      rw [hts] at htsm; cases htsm
      exact ⟨ts', by simp [GhostMtState.threads_setThread], hmain_run rfl hrunm⟩
    · exact ⟨tsm, by simp [GhostMtState.threads_setThread, Ne.symm htm, htsm], hrunm⟩
  · simp only [GhostMtState.threads_setThread] at hts0
    by_cases h : (t == tid) = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at hts0; subst hts0; exact hdep
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hts0; exact mtStateWfU_sigTrampolineDepth hwf hts0

/-- Per-thread register ownership held inside `MtStateInterpU` for thread `t` iff `t` is currently
    blocked in `FUTEX_WAIT` (`status = .Running ∧ futexWait.isSome`). -/
def blockedRegOfThreadU {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (t : Tid) : MtIPropFor Extra :=
  match ms.threads t with
  | some ts =>
    if ts.status == .Running && ts.futexWait.isSome then
      ownMtFrag (atTid t (fragRegs (machineRegsOfThread ts)))
    else iprop(emp)
  | none => iprop(emp)

/-- Separating conjunction of `blockedRegOfThreadU ms t` for all `1 ≤ t ≤ k`. -/
def blockedRegsPoolU {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) : Nat → MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(blockedRegsPoolU ms k ∗ blockedRegOfThreadU ms (k + 1))

/-- Per-thread register ownership handed back to thread `t ≠ tid` when `t` transitions from
    blocked (`futexWait.isSome`) to runnable (`futexWait.isNone`) in a step by `tid`. -/
def wokenRegOfThreadU {Extra : Nat → Iris.GFunctor} (ms ms' : GhostMtState) (tid t : Tid) :
    MtIPropFor Extra :=
  if t = tid then iprop(emp)
  else match ms.threads t, ms'.threads t with
    | some ts, some ts' =>
      if ts.status == .Running && ts.futexWait.isSome &&
         ts'.status == .Running && ts'.futexWait.isNone then
        ownMtFrag (atTid t (fragRegs (machineRegsOfThread ts')))
      else iprop(emp)
    | _, _ => iprop(emp)

/-- Separating conjunction of `wokenRegOfThreadU ms ms' tid t` for all `1 ≤ t ≤ k`. -/
def wokenRegsPoolU {Extra : Nat → Iris.GFunctor} (ms ms' : GhostMtState) (tid : Tid) :
    Nat → MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(wokenRegsPoolU ms ms' tid k ∗ wokenRegOfThreadU ms ms' tid (k + 1))

theorem blockedRegOfThreadU_eq {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (t : Tid) :
    blockedRegOfThreadU (Extra := Extra) ms t =
      match ms.threads t with
      | some ts =>
        if ts.status == .Running && ts.futexWait.isSome then
          ownMtFrag (atTid t (fragRegs (machineRegsOfThread ts)))
        else iprop(emp)
      | none => iprop(emp) := by rfl

theorem blockedRegsPoolU_zero {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    blockedRegsPoolU (Extra := Extra) ms 0 = iprop(emp) := by rfl

theorem blockedRegsPoolU_succ {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (k : Nat) :
    blockedRegsPoolU (Extra := Extra) ms (k + 1) =
      iprop(blockedRegsPoolU ms k ∗ blockedRegOfThreadU ms (k + 1)) := by rfl

theorem wokenRegOfThreadU_eq {Extra : Nat → Iris.GFunctor} (ms ms' : GhostMtState) (tid t : Tid) :
    wokenRegOfThreadU (Extra := Extra) ms ms' tid t =
      if t = tid then iprop(emp)
      else match ms.threads t, ms'.threads t with
        | some ts, some ts' =>
          if ts.status == .Running && ts.futexWait.isSome &&
             ts'.status == .Running && ts'.futexWait.isNone then
            ownMtFrag (atTid t (fragRegs (machineRegsOfThread ts')))
          else iprop(emp)
        | _, _ => iprop(emp) := by rfl

theorem wokenRegsPoolU_zero {Extra : Nat → Iris.GFunctor} (ms ms' : GhostMtState) (tid : Tid) :
    wokenRegsPoolU (Extra := Extra) ms ms' tid 0 = iprop(emp) := by rfl

theorem wokenRegsPoolU_succ {Extra : Nat → Iris.GFunctor} (ms ms' : GhostMtState) (tid : Tid) (k : Nat) :
    wokenRegsPoolU (Extra := Extra) ms ms' tid (k + 1) =
      iprop(wokenRegsPoolU ms ms' tid k ∗ wokenRegOfThreadU ms ms' tid (k + 1)) := by rfl

theorem blockedRegsPoolU_congr {Extra : Nat → Iris.GFunctor} {ms1 ms2 : GhostMtState} {k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → blockedRegOfThreadU (Extra := Extra) ms1 t = blockedRegOfThreadU ms2 t) :
    blockedRegsPoolU (Extra := Extra) ms1 k = blockedRegsPoolU ms2 k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change iprop(blockedRegsPoolU ms1 m ∗ blockedRegOfThreadU ms1 (m + 1)) =
      iprop(blockedRegsPoolU ms2 m ∗ blockedRegOfThreadU ms2 (m + 1))
    rw [ih (fun t h1 hle => h t h1 (Nat.le_succ_of_le hle)),
        h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _)]

theorem blockedRegsPoolU_ofSingle {Extra : Nat → Iris.GFunctor} (s : State) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      blockedRegsPoolU (GhostMtState.ofSingle s) ((GhostMtState.ofSingle s).nextTid - 1) := by
  change (iprop(emp) : MtIPropFor Extra) ⊢ iprop(emp ∗ blockedRegOfThreadU (GhostMtState.ofSingle s) 1)
  have h1 : blockedRegOfThreadU (Extra := Extra) (GhostMtState.ofSingle s) 1 = iprop(emp) := by
    simp [blockedRegOfThreadU, GhostMtState.threads_ofSingle, mainTid, ThreadState.ofSingle]
  rw [h1]
  exact Iris.BI.emp_sep.mpr

theorem blockedRegsPoolU_applyThreadSingle {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hawake : ts.futexWait = none) :
    blockedRegsPoolU (Extra := Extra) (ms.applyThreadSingle tid ts s' newMon invOthers)
      ((ms.applyThreadSingle tid ts s' newMon invOthers).nextTid - 1) =
      blockedRegsPoolU ms (ms.nextTid - 1) := by
  refine blockedRegsPoolU_congr fun t _ _ => ?_
  unfold blockedRegOfThreadU
  by_cases ht : t = tid
  · subst ht
    rw [GhostMtState.threads_applyThreadSingle_self]
    simp [hts, hawake]
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht]
    cases invOthers with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases ms.threads t with
      | none => rfl
      | some ts0 => rfl

theorem blockedRegsPoolU_setThread_awake {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts ts' : ThreadState} (hts : ms.threads tid = some ts)
    (hawake : ts.futexWait = none) (hawake' : ts'.futexWait = none) :
    blockedRegsPoolU (Extra := Extra) (ms.setThread tid ts') ((ms.setThread tid ts').nextTid - 1) =
      blockedRegsPoolU ms (ms.nextTid - 1) := by
  refine blockedRegsPoolU_congr fun t _ _ => ?_
  unfold blockedRegOfThreadU
  rw [GhostMtState.threads_setThread]
  by_cases ht : t = tid
  · subst ht; simp [hts, hawake, hawake']
  · simp [ht]

theorem wokenRegsPoolU_trivial {Extra : Nat → Iris.GFunctor} {ms ms' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid → wokenRegOfThreadU (Extra := Extra) ms ms' tid t = iprop(emp)) :
    (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms ms' tid k := by
  induction k with
  | zero => exact .rfl
  | succ m ih =>
    change (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(wokenRegsPoolU ms ms' tid m ∗ wokenRegOfThreadU ms ms' tid (m + 1))
    have hlast : wokenRegOfThreadU (Extra := Extra) ms ms' tid (m + 1) = iprop(emp) := by
      by_cases heq : m + 1 = tid
      · simp [wokenRegOfThreadU, heq]
      · exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) heq
    rw [hlast]
    exact Iris.BI.sep_emp.mpr.trans
      (Iris.BI.sep_mono (ih fun t h1 hle hne => h t h1 (Nat.le_succ_of_le hle) hne) .rfl)

theorem wokenRegsPoolU_applyThreadSingle {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool} :
    (iprop(emp) : MtIPropFor Extra) ⊢
      wokenRegsPoolU ms (ms.applyThreadSingle tid ts s' newMon invOthers) tid (ms.nextTid - 1) := by
  refine wokenRegsPoolU_trivial fun t _ _ hne => ?_
  unfold wokenRegOfThreadU
  simp only [hne, ↓reduceIte]
  rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hne]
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

theorem wokenRegsPoolU_setThread {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts' : ThreadState} :
    (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms (ms.setThread tid ts') tid (ms.nextTid - 1) := by
  refine wokenRegsPoolU_trivial fun t _ _ hne => ?_
  unfold wokenRegOfThreadU
  simp only [hne, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  cases ms.threads t with
  | none => rfl
  | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]

/-- Default termination stopping predicate: the process has terminated (`ProcessTerminated`)
    with some `term : TermOutcome` satisfying `Φ_exit ms term tr`. -/
@[expose] def termStop
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (ms : MtState) (tr : List Arm64.Effect) : Prop :=
  ∃ term : TermOutcome, ProcessTerminated ms term ∧ Φ_exit ms term tr

/-- General unified Iris machine state interpretation `MtStateInterpStop prog stop ms tr`,
    parameterized by an arbitrary stopping predicate `stop : MtState → List Arm64.Effect → Prop`:
    - authoritative machine state `ownMtStateAuth ms`,
    - single/multi-threaded spawn authority `ownSpawnAuth (mtIsMultiThreaded ms)`,
    - authoritative 4-channel effect trace `∃ rem, ownTraceChanAuth tr rem`,
    - well-formedness `MtStateWfU ms`,
    - running-or-stopped condition `ms.procStatus = .Running ∨ stop ms.ms tr`,
    - blocked-waiter register pool `blockedRegsPoolU ms (ms.nextTid - 1)` while running. -/
def MtStateInterpStop {Extra : Nat → Iris.GFunctor}
    (_prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (ms : GhostMtState) (tr : List Arm64.Effect) : MtIPropFor Extra :=
  iprop(
    ownMtStateAuth ms ∗
    ownSpawnAuth (mtIsMultiThreaded ms) ∗
    (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
    ⌜MtStateWfU ms⌝ ∗
    ⌜ms.procStatus = .Running ∨ stop ms.ms tr⌝ ∗
    (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else iprop(emp)) ∗
    (if ms.shared.groupExit.isNone then ownExclMonAuth ms else iprop(emp))
  )

theorem mtStateInterpStop_intro {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tr : List Arm64.Effect}
    (hwf : MtStateWfU ms)
    (hstop : ms.procStatus = .Running ∨ stop ms.ms tr) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
          (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else iprop(emp)) ∗
          (if ms.shared.groupExit.isNone then ownExclMonAuth ms else iprop(emp))) ⊢
      MtStateInterpStop prog stop ms tr := by
  unfold MtStateInterpStop
  exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (mtU_sep_pure_intro_l hwf (mtU_sep_pure_intro_l hstop .rfl))))

/-- Unified Iris machine state interpretation specialized to process termination `termStop Φ_exit`. -/
def MtStateInterpU {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (ms : GhostMtState) (tr : List Arm64.Effect) : MtIPropFor Extra :=
  MtStateInterpStop prog (termStop Φ_exit) ms tr

theorem mtStateInterpU_intro {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tr : List Arm64.Effect}
    (hwf : MtStateWfU ms)
    (hterm : ms.procStatus = .Running ∨
      (∃ term : TermOutcome, ProcessTerminated ms.ms term ∧ Φ_exit ms.ms term tr)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
          (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else iprop(emp)) ∗
          (if ms.shared.groupExit.isNone then ownExclMonAuth ms else iprop(emp))) ⊢
      MtStateInterpU prog Φ_exit ms tr :=
  mtStateInterpStop_intro hwf hterm

/-! ## 3. Unified `wpPreMode` & Fixed Points (`twpGen`, `wpGen`, `wpMode`, `twp`, `wp`) -/

/-- Carrier type for CPS weakest preconditions over `{Extra : Nat → Iris.GFunctor}`. -/
abbrev WpCarrier (Extra : Nat → Iris.GFunctor) :=
  Tid → CoPset → BitVec 64 → MtIPropFor Extra

/-- Single-step progress predicate for logical thread `tid` in state `ms` under `prog`. -/
def ThreadCanStepOrDoneU (prog : Arm64.Program) (ms : GhostMtState) (tid : Tid) : Prop :=
  ms.shared.groupExit.isSome ∨
  (match ms.threads tid with
   | none => True
   | some ts => ts.isRunnable = false) ∨
  (∃ os ms'_raw, liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw)

/-- Post-step status of thread `tid` in `ms'`: done, runnable at `pc`, or blocked in `FUTEX_WAIT`. -/
inductive ThreadNextU where
  | done
  | runnable (pc : BitVec 64)
  | blocked (pc : BitVec 64) (rb : MachineRegs)

/-- Compute the post-step status `ThreadNextU` of thread `tid` in state `ms'`. -/
def threadNextU (ms' : GhostMtState) (tid : Tid) : ThreadNextU :=
  if ms'.shared.groupExit.isSome then .done
  else match ms'.threads tid with
    | some ts' =>
      if ts'.status == .Running then
        match ts'.futexWait with
        | none => .runnable ts'.pc
        | some _ => .blocked ts'.pc (machineRegsOfThread ts')
      else .done
    | none => .done

/-- Mode-aware continuation WP associated with a `ThreadNextU` outcome for thread `tid` at mask `E`:
    - `.done` → `emp`,
    - `.runnable pc'` → `wp tid E pc'`,
    - `.blocked pc' rb'` → `⌜False⌝` in `.tot` (forbidding total-correctness deadlock on
      `FUTEX_WAIT`), or the wake-up wand `regsOwnAt tid { rb' with x0 := 0 } -∗ wp tid E (pc' + 4)`
      in `.div`. -/
def threadContOf {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) : ThreadNextU → MtIPropFor Extra
  | .done => iprop(emp)
  | .runnable pc' => wp tid E pc'
  | .blocked pc' rb' =>
    match m with
    | .tot => iprop(⌜False⌝)
    | .div =>
      iprop(ownMtFrag (atTid tid (fragRegs { rb' with x0 := 0#64 })) -∗ wp tid E (pc' + 4#64))

/-- Mode-aware continuation WP required for thread `tid` at mask `E` in state `ms'`. -/
def threadContU {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (wp : WpCarrier Extra) (ms' : GhostMtState) (tid : Tid) (E : CoPset) : MtIPropFor Extra :=
  threadContOf m wp tid E (threadNextU ms' tid)

theorem threadContOf_tot_to_div {Extra : Nat → Iris.GFunctor}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (tn : ThreadNextU) :
    threadContOf .tot wp tid E tn ⊢ threadContOf .div wp tid E tn := by
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.pure_elim' False.elim

theorem threadContU_tot_to_div {Extra : Nat → Iris.GFunctor}
    (wp : WpCarrier Extra) (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadContU .tot wp ms' tid E ⊢ threadContU .div wp ms' tid E :=
  threadContOf_tot_to_div wp tid E (threadNextU ms' tid)

/-- General single-step mode-parameterized atomic WP modality `wpOneStepModeStop` over an arbitrary
    stopping predicate `stop : MtState → List Arm64.Effect → Prop`:
    after opening mask `E` to `∅`, either discharges immediately via `⌜stop ms.ms tr⌝` (0 steps,
    e.g. reaching a sentinel return address), or executes one atomic step of logical thread `tid`
    (mapped to live OS thread `os`) at `pc`, choosing an updated `ms' : GhostMtState` matching
    `ms'_raw` and `GhostMtStepRel ms ms' tid`, returning `Post (threadNextU ms' tid)`, and handing
    any newly spawned child thread to `childWp`. -/
def wpOneStepModeStop {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∀ (ms : GhostMtState) (tr : List Arm64.Effect),
    MtStateInterpStop prog stop ms tr -∗
    ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
    |={E, ∅}=> (
      ⌜stop ms.ms tr⌝ ∨
      (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
       ∀ (os : Tid) (ms'_raw : MtState), ⌜liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
         laterMode m iprop(lcMode m -∗
           |={∅, E}=> (∃ ms' : GhostMtState,
             ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
             MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
             Post (threadNextU ms' tid) ∗
             wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then threadContU m childWp ms' ms.nextTid ⊤
              else iprop(emp)))))))

/-- Single-step mode-parameterized atomic WP modality specialized to `termStop Φ_exit`. -/
def wpOneStepMode {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIPropFor Extra) : MtIPropFor Extra :=
  wpOneStepModeStop m prog (termStop Φ_exit) childWp tid E pc Post

/-- General mode-parameterized step operator `wpPreModeStop` over an arbitrary stopping predicate
    `stop : MtState → List Arm64.Effect → Prop`. -/
def wpPreModeStop {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (wp : WpCarrier Extra) : WpCarrier Extra :=
  fun tid E pc => wpOneStepModeStop m prog stop wp tid E pc (threadContOf m wp tid E)

/-- Unified mode-parameterized step operator `wpPreMode` specialized to `termStop Φ_exit`. -/
def wpPreMode {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (wp : WpCarrier Extra) : WpCarrier Extra :=
  wpPreModeStop m prog (termStop Φ_exit) wp

theorem mtStateInterpStop_eq {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (stop : MtState → List Arm64.Effect → Prop)
    (ms : GhostMtState) (tr : List Arm64.Effect) :
    MtStateInterpStop (Extra := Extra) prog stop ms tr =
      iprop(
        ownMtStateAuth ms ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
        ⌜MtStateWfU ms⌝ ∗
        ⌜ms.procStatus = .Running ∨ stop ms.ms tr⌝ ∗
        (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else iprop(emp)) ∗
        (if ms.shared.groupExit.isNone then ownExclMonAuth ms else iprop(emp))
      ) := by rfl

theorem mtStateInterpU_eq {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (ms : GhostMtState) (tr : List Arm64.Effect) :
    MtStateInterpU (Extra := Extra) prog Φ_exit ms tr =
      MtStateInterpStop prog (termStop Φ_exit) ms tr := by rfl

theorem threadCanStepOrDoneU_eq (prog : Arm64.Program) (ms : GhostMtState) (tid : Tid) :
    ThreadCanStepOrDoneU prog ms tid =
      (ms.shared.groupExit.isSome ∨
       (match ms.threads tid with
        | none => True
        | some ts => ts.isRunnable = false) ∨
       (∃ os ms'_raw, liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw)) := by rfl

theorem threadNextU_eq (ms' : GhostMtState) (tid : Tid) :
    threadNextU ms' tid =
      (if ms'.shared.groupExit.isSome then .done
       else match ms'.threads tid with
         | some ts' =>
           if ts'.status == .Running then
             match ts'.futexWait with
             | none => .runnable ts'.pc
             | some _ => .blocked ts'.pc (machineRegsOfThread ts')
           else .done
         | none => .done) := by rfl

theorem threadContOf_done {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) :
    threadContOf m wp tid E .done = iprop(emp) := by rfl

theorem threadContOf_runnable {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (pc' : BitVec 64) :
    threadContOf m wp tid E (.runnable pc') = wp tid E pc' := by rfl

theorem threadContOf_blocked_tot {Extra : Nat → Iris.GFunctor}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (pc' : BitVec 64) (rb' : MachineRegs) :
    threadContOf .tot wp tid E (.blocked pc' rb') = iprop(⌜False⌝) := by rfl

theorem threadContOf_blocked_div {Extra : Nat → Iris.GFunctor}
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (pc' : BitVec 64) (rb' : MachineRegs) :
    threadContOf .div wp tid E (.blocked pc' rb') =
      iprop(ownMtFrag (atTid tid (fragRegs { rb' with x0 := 0#64 })) -∗ wp tid E (pc' + 4#64)) := by rfl

theorem threadContU_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (wp : WpCarrier Extra) (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadContU m wp ms' tid E = threadContOf m wp tid E (threadNextU ms' tid) := by rfl

theorem wpOneStepModeStop_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIPropFor Extra) :
    wpOneStepModeStop m prog stop childWp tid E pc Post =
      iprop(∀ (ms : GhostMtState) (tr : List Arm64.Effect),
        MtStateInterpStop prog stop ms tr -∗
        ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
        |={E, ∅}=> (
          ⌜stop ms.ms tr⌝ ∨
          (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
           ∀ (os : Tid) (ms'_raw : MtState), ⌜liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
             laterMode m iprop(lcMode m -∗
               |={∅, E}=> (∃ ms' : GhostMtState,
                 ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                 MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                 Post (threadNextU ms' tid) ∗
                 wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid then threadContU m childWp ms' ms.nextTid ⊤
                  else iprop(emp))))))) := by rfl

theorem wpOneStepMode_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (childWp : WpCarrier Extra)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIPropFor Extra) :
    wpOneStepMode m prog Φ_exit childWp tid E pc Post =
      wpOneStepModeStop m prog (termStop Φ_exit) childWp tid E pc Post := by rfl

theorem wpPreModeStop_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreModeStop m prog stop wp tid E pc =
      wpOneStepModeStop m prog stop wp tid E pc (threadContOf m wp tid E) := by rfl

theorem wpPreMode_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (wp : WpCarrier Extra) (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreMode m prog Φ_exit wp tid E pc =
      wpPreModeStop m prog (termStop Φ_exit) wp tid E pc := by rfl

private theorem threadContOf_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {W1 W2 : WpCarrier Extra} (h : ∀ t e p, W1 t e p ⊢ W2 t e p)
    (tid : Tid) (E : CoPset) (tn : ThreadNextU) :
    threadContOf m W1 tid E tn ⊢ threadContOf m W2 tid E tn := by
  cases tn with
  | done => exact .rfl
  | runnable pc' => exact h tid E pc'
  | blocked pc' rb' =>
    cases m with
    | tot => exact .rfl
    | div => exact Iris.BI.wand_mono .rfl (h tid E (pc' + 4#64))

private theorem threadContU_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {W1 W2 : WpCarrier Extra} (h : ∀ t e p, W1 t e p ⊢ W2 t e p)
    (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadContU m W1 ms' tid E ⊢ threadContU m W2 ms' tid E :=
  threadContOf_mono h tid E (threadNextU ms' tid)

private theorem threadContU_ne {Extra : Nat → Iris.GFunctor} {n : Nat}
    {m : WpMode} {W1 W2 : WpCarrier Extra} (h : W1 ≡{n}≡ W2)
    (ms' : GhostMtState) (tid : Tid) (E : CoPset) :
    threadContU m W1 ms' tid E ≡{n}≡ threadContU m W2 ms' tid E := by
  unfold threadContU threadContOf
  cases threadNextU ms' tid with
  | done => exact OFE.Dist.rfl
  | runnable pc' => exact h tid E pc'
  | blocked pc' rb' =>
    cases m with
    | tot => exact OFE.Dist.rfl
    | div => exact Iris.BI.wand_ne.ne .rfl (h tid E (pc' + 4#64))

private theorem mtStep_not_of_groupExitU {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {st : ExecStatus} (hge : ms.shared.groupExit = some st) (hstep : MtStep prog ms tid ms') :
    False := by
  cases hstep with
  | exec h => rw [hge] at h; cases h
  | exec_svc h => rw [hge] at h; cases h
  | exec_svc_movprfx h => rw [hge] at h; cases h
  | halt_unmapped h => rw [hge] at h; cases h
  | deliver_sig _ h => rw [hge] at h; cases h
  | exec_rt_sigreturn_trampoline _ h => rw [hge] at h; cases h
  | futex_signal_wake _ h => rw [hge] at h; cases h
  | futex_spurious_wake h => rw [hge] at h; cases h
  | futex_deadlock_stutter h => rw [hge] at h; cases h

private theorem mtStep_not_of_noneU {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (hts : ms.threads tid = none) (hstep : MtStep prog ms tid ms') : False := by
  cases hstep with
  | exec _ h => rw [hts] at h; cases h
  | exec_svc _ h => rw [hts] at h; cases h
  | exec_svc_movprfx _ h => rw [hts] at h; cases h
  | halt_unmapped _ h => rw [hts] at h; cases h
  | deliver_sig _ _ h => rw [hts] at h; cases h
  | exec_rt_sigreturn_trampoline _ _ h => rw [hts] at h; cases h
  | futex_signal_wake _ _ h => rw [hts] at h; cases h
  | futex_spurious_wake _ h => rw [hts] at h; cases h
  | futex_deadlock_stutter _ h => rw [hts] at h; cases h

private theorem mtStep_not_of_not_runningU {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (hts : ms.threads tid = some ts) (hrun : ts.status ≠ .Running)
    (hstep : MtStep prog ms tid ms') : False := by
  cases hstep with
  | exec _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_svc _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_svc_movprfx _ h hr => rw [hts] at h; cases h; exact hrun hr
  | halt_unmapped _ h hr => rw [hts] at h; cases h; exact hrun hr
  | deliver_sig _ _ h hr => rw [hts] at h; cases h; exact hrun hr
  | exec_rt_sigreturn_trampoline _ _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_signal_wake _ _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_spurious_wake _ h hr => rw [hts] at h; cases h; exact hrun hr
  | futex_deadlock_stutter _ h hr => rw [hts] at h; cases h; exact hrun hr

theorem wpOneStepModeStop_here {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} {P : MtIPropFor Extra}
    (h : P ⊢ ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
      MtStateInterpStop prog stop ms tr -∗
      ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
      |={E, ∅}=> ⌜stop ms.ms tr⌝) :
    P ⊢ wpOneStepModeStop m prog stop childWp tid E pc Post := by
  unfold wpOneStepModeStop
  refine h.trans ?_
  refine Iris.BI.forall_intro fun ms => (Iris.BI.forall_elim ms).trans ?_
  refine Iris.BI.forall_intro fun tr => (Iris.BI.forall_elim tr).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  apply Iris.BI.wand_intro
  exact (Iris.BI.wand_elim .rfl).trans (fupd_mono Iris.BI.or_intro_l)

theorem wpOneStepModeStop_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp1 childWp2 : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post1 Post2 : ThreadNextU → MtIPropFor Extra}
    (hChild : ∀ t e p, childWp1 t e p ⊢ childWp2 t e p)
    (hPost : ∀ tn, Post1 tn ⊢ Post2 tn) :
    wpOneStepModeStop m prog stop childWp1 tid E pc Post1 ⊢
      wpOneStepModeStop m prog stop childWp2 tid E pc Post2 := by
  unfold wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => (Iris.BI.forall_elim ms).trans ?_
  refine Iris.BI.forall_intro fun tr => (Iris.BI.forall_elim tr).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (fupd_mono (Iris.BI.or_mono .rfl (Iris.BI.sep_mono .rfl ?_)))
  refine Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans ?_
  refine Iris.BI.forall_intro fun ms'_raw => (Iris.BI.forall_elim ms'_raw).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (laterMode_mono (Iris.BI.wand_mono .rfl (fupd_mono ?_)))
  refine Iris.BI.exists_mono fun ms' => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (hPost _) (Iris.BI.sep_mono .rfl ?_)))
  split
  · exact threadContU_mono hChild ms' ms.nextTid ⊤
  · exact .rfl

theorem wpOneStepMode_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp1 childWp2 : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post1 Post2 : ThreadNextU → MtIPropFor Extra}
    (hChild : ∀ t e p, childWp1 t e p ⊢ childWp2 t e p)
    (hPost : ∀ tn, Post1 tn ⊢ Post2 tn) :
    wpOneStepMode m prog Φ_exit childWp1 tid E pc Post1 ⊢
      wpOneStepMode m prog Φ_exit childWp2 tid E pc Post2 :=
  wpOneStepModeStop_mono hChild hPost

theorem wpPreModeStop_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W1 W2 : WpCarrier Extra}
    (h : ∀ t e p, W1 t e p ⊢ W2 t e p)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreModeStop m prog stop W1 tid E pc ⊢ wpPreModeStop m prog stop W2 tid E pc :=
  wpOneStepModeStop_mono h (threadContOf_mono h tid E)

theorem wpPreMode_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {W1 W2 : WpCarrier Extra}
    (h : ∀ t e p, W1 t e p ⊢ W2 t e p)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreMode m prog Φ_exit W1 tid E pc ⊢ wpPreMode m prog Φ_exit W2 tid E pc :=
  wpPreModeStop_mono h tid E pc

theorem wpPreModeStop_mono_stop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop1 stop2 : MtState → List Arm64.Effect → Prop}
    (hstop : ∀ ms tr, stop1 ms tr → stop2 ms tr)
    {W1 W2 : WpCarrier Extra}
    (hW : ∀ t e p, W1 t e p ⊢ W2 t e p)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreModeStop m prog stop1 W1 tid E pc ⊢ wpPreModeStop m prog stop2 W2 tid E pc := by
  unfold wpPreModeStop wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  cases hge : ms.shared.groupExit with
  | some st =>
    refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
    refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
    refine mtU_sep_pure_intro_l (Or.inl (by simp [hge])) ?_
    refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
    apply Iris.BI.wand_intro
    exact Iris.BI.sep_comm.mp.trans
      (mtU_sep_pure_elim_l fun ⟨_, hstep⟩ => False.elim (mtStep_not_of_groupExitU hge hstep))
  | none =>
    have hsi_eq : MtStateInterpStop (Extra := Extra) prog stop2 ms tr ⊢
        MtStateInterpStop prog stop1 ms tr := by
      unfold MtStateInterpStop
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun _ => ?_) .rfl))))
      exact Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge])
    have hsi_fwd : ∀ ms' tr',
        MtStateInterpStop (Extra := Extra) prog stop1 ms' tr' ⊢
          MtStateInterpStop prog stop2 ms' tr' := by
      intro ms' tr'
      unfold MtStateInterpStop
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun h => ?_) .rfl))))
      rcases h with hrun | hs
      · exact Or.inl hrun
      · exact Or.inr (hstop ms'.ms tr' hs)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono
      ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) hsi_eq) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
    refine (Iris.BI.wand_elim .rfl).trans (fupd_mono (Iris.BI.or_mono
      (Iris.BI.pure_mono (hstop ms.ms tr)) (Iris.BI.sep_mono .rfl ?_)))
    refine Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans ?_
    refine Iris.BI.forall_intro fun ms'_raw => (Iris.BI.forall_elim ms'_raw).trans ?_
    apply Iris.BI.wand_intro
    refine (Iris.BI.wand_elim .rfl).trans (laterMode_mono (Iris.BI.wand_mono .rfl (fupd_mono ?_)))
    refine Iris.BI.exists_mono fun ms' => Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono (hsi_fwd ms' _) (Iris.BI.sep_mono (threadContOf_mono hW tid E _)
        (Iris.BI.sep_mono .rfl ?_)))
    split
    · exact threadContU_mono hW ms' ms.nextTid ⊤
    · exact .rfl

theorem wpPreMode_mono_post {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ1 Φ2 : MtState → TermOutcome → List Arm64.Effect → Prop}
    (hΦ : ∀ ms term tr, Φ1 ms term tr → Φ2 ms term tr)
    {W1 W2 : WpCarrier Extra}
    (hW : ∀ t e p, W1 t e p ⊢ W2 t e p)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreMode m prog Φ1 W1 tid E pc ⊢ wpPreMode m prog Φ2 W2 tid E pc :=
  wpPreModeStop_mono_stop (fun ms tr ⟨term, ht, hp⟩ => ⟨term, ht, hΦ ms term tr hp⟩) hW tid E pc

/-- Lifting a single `.tot` step to `.div` delivers `£ 1` directly into the continuation `Post`. -/
theorem wpOneStepModeStop_tot_to_div_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStop .tot prog stop childWp tid E pc
        (fun tn => iprop((£ 1 : MtIPropFor Extra) -∗ Post tn)) ⊢
      wpOneStepModeStop .div prog stop childWp tid E pc Post := by
  unfold wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => (Iris.BI.forall_elim ms).trans ?_
  refine Iris.BI.forall_intro fun tr => (Iris.BI.forall_elim tr).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (fupd_mono (Iris.BI.or_mono .rfl (Iris.BI.sep_mono .rfl ?_)))
  refine Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans ?_
  refine Iris.BI.forall_intro fun ms'_raw => (Iris.BI.forall_elim ms'_raw).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  simp only [laterMode_tot, laterMode_div, lcMode_tot, lcMode_div]
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono ?_)
  apply Iris.BI.wand_intro
  have h1 : iprop((emp -∗ |={∅, E}=> (∃ ms' : GhostMtState,
      ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
      MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
      ((£ 1 : MtIPropFor Extra) -∗ Post (threadNextU ms' tid)) ∗
      wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      (if ms'.nextTid > ms.nextTid then threadContU .tot childWp ms' ms.nextTid ⊤ else iprop(emp)))) ∗
      (£ 1 : MtIPropFor Extra)) ⊢
      iprop((|={∅, E}=> (∃ ms' : GhostMtState,
      ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
      MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
      ((£ 1 : MtIPropFor Extra) -∗ Post (threadNextU ms' tid)) ∗
      wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
      (if ms'.nextTid > ms.nextTid then threadContU .tot childWp ms' ms.nextTid ⊤ else iprop(emp)))) ∗
      (£ 1 : MtIPropFor Extra)) :=
    Iris.BI.sep_mono (Iris.BI.sep_emp.mpr.trans (Iris.BI.wand_elim .rfl)) .rfl
  refine h1.trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_exists_elim_lU fun ms' => Iris.BI.exists_intro_trans ms' ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine swap3U.trans (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) (Iris.BI.sep_mono .rfl ?_))
  split
  · exact threadContU_tot_to_div childWp ms' ms.nextTid ⊤
  · exact .rfl

theorem wpOneStepMode_tot_to_div_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepMode .tot prog Φ_exit childWp tid E pc
        (fun tn => iprop((£ 1 : MtIPropFor Extra) -∗ Post tn)) ⊢
      wpOneStepMode .div prog Φ_exit childWp tid E pc Post :=
  wpOneStepModeStop_tot_to_div_lc

theorem wpOneStepModeStop_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStop .tot prog stop childWp tid E pc Post ⊢
      wpOneStepModeStop .div prog stop childWp tid E pc Post :=
  (wpOneStepModeStop_mono (fun _ _ _ => .rfl) (fun _ => Iris.BI.wand_intro Iris.BI.sep_elim_left)).trans
    wpOneStepModeStop_tot_to_div_lc

theorem wpOneStepMode_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepMode .tot prog Φ_exit childWp tid E pc Post ⊢
      wpOneStepMode .div prog Φ_exit childWp tid E pc Post :=
  wpOneStepModeStop_tot_to_div

theorem wpPreModeStop_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpPreModeStop .tot prog stop W tid E pc ⊢ wpPreModeStop .div prog stop W tid E pc :=
  (wpOneStepModeStop_mono (fun _ _ _ => .rfl) (threadContOf_tot_to_div W tid E)).trans
    wpOneStepModeStop_tot_to_div

theorem wpPreMode_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpPreMode .tot prog Φ_exit W tid E pc ⊢ wpPreMode .div prog Φ_exit W tid E pc :=
  wpPreModeStop_tot_to_div

instance wpPreModeStop_div_contractive {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop) :
    OFE.Contractive (wpPreModeStop (Extra := Extra) .div prog stop) where
  distLater_dist {n W1 W2} hdist tid E pc := by
    unfold wpPreModeStop wpOneStepModeStop
    apply Iris.BI.forall_ne; intro ms
    apply Iris.BI.forall_ne; intro tr
    apply Iris.BI.wand_ne.ne .rfl
    apply Iris.BI.wand_ne.ne .rfl
    apply fupd_ne.ne
    apply Iris.BI.or_ne.ne .rfl
    apply Iris.BI.sep_ne.ne .rfl
    apply Iris.BI.forall_ne; intro os
    apply Iris.BI.forall_ne; intro ms'_raw
    apply Iris.BI.wand_ne.ne .rfl
    simp only [laterMode_div]
    apply (OFE.Contractive.distLater_dist (f := BIBase.later (PROP := MtIPropFor Extra)))
    intro m hm
    apply Iris.BI.wand_ne.ne .rfl
    apply fupd_ne.ne
    apply Iris.BI.exists_ne; intro ms'
    apply Iris.BI.sep_ne.ne .rfl
    apply Iris.BI.sep_ne.ne .rfl
    apply Iris.BI.sep_ne.ne
    · exact threadContU_ne (hdist m hm) ms' tid E
    · apply Iris.BI.sep_ne.ne .rfl
      split
      · exact threadContU_ne (hdist m hm) ms' ms.nextTid ⊤
      · exact OFE.Dist.rfl

instance wpPreMode_div_contractive {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) :
    OFE.Contractive (wpPreMode (Extra := Extra) .div prog Φ_exit) :=
  wpPreModeStop_div_contractive prog (termStop Φ_exit)

/-- General total-correctness weakest precondition `twpStop`, defined as the Knaster–Tarski
    least fixed point of `wpPreModeStop .tot prog stop`. -/
def twpStop {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop) : WpCarrier Extra :=
  fun tid E pc =>
    iprop(∀ W : WpCarrier Extra,
      ⌜∀ t e p, wpPreModeStop .tot prog stop W t e p ⊢ W t e p⌝ → W tid E pc)

theorem twpStop_ind {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra}
    (h : ∀ t e p, wpPreModeStop .tot prog stop W t e p ⊢ W t e p)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    twpStop prog stop tid E pc ⊢ W tid E pc := by
  unfold twpStop
  refine (Iris.BI.forall_elim W).trans ?_
  exact (Iris.BI.and_intro .rfl (Iris.BI.pure_intro h)).trans (Iris.BI.imp_elim .rfl)

theorem twpStop_fold {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpPreModeStop (Extra := Extra) .tot prog stop (twpStop prog stop) tid E pc ⊢
      twpStop prog stop tid E pc := by
  unfold twpStop
  refine Iris.BI.forall_intro fun W => Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun h => ?_)
  exact (wpPreModeStop_mono (twpStop_ind h) tid E pc).trans (h tid E pc)

theorem twpStop_unfold {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    twpStop (Extra := Extra) prog stop tid E pc ⊢
      wpPreModeStop .tot prog stop (twpStop prog stop) tid E pc :=
  twpStop_ind (fun t e p => wpPreModeStop_mono (fun _ _ _ => twpStop_fold) t e p) tid E pc

theorem twpStop_mono {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop1 stop2 : MtState → List Arm64.Effect → Prop}
    (hstop : ∀ ms tr, stop1 ms tr → stop2 ms tr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    twpStop (Extra := Extra) prog stop1 tid E pc ⊢ twpStop prog stop2 tid E pc :=
  twpStop_ind (fun t e p =>
    (wpPreModeStop_mono_stop hstop (fun _ _ _ => .rfl) t e p).trans twpStop_fold) tid E pc

theorem twpStop_here_fupd {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : P ⊢ ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
      MtStateInterpStop prog stop ms tr -∗
      ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
      |={E, ∅}=> ⌜stop ms.ms tr⌝) :
    P ⊢ twpStop prog stop tid E pc :=
  (wpOneStepModeStop_here h).trans twpStop_fold

theorem twpStop_here {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : P ⊢ ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
      MtStateInterpStop prog stop ms tr -∗
      ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
      |={E, E}=> (⌜stop ms.ms tr⌝ ∗ MtStateInterpStop prog stop ms tr)) :
    P ⊢ twpStop prog stop tid E pc := by
  refine twpStop_here_fupd (h.trans ?_)
  refine Iris.BI.forall_intro fun ms => (Iris.BI.forall_elim ms).trans ?_
  refine Iris.BI.forall_intro fun tr => (Iris.BI.forall_elim tr).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ((fupd_mono ?_).trans fupd_trans)
  exact Iris.BI.sep_elim_left.trans fupd_empty_mask_introU

/-- General partial-correctness weakest precondition `wpStop`, defined as the Banach fixed point
    (`Iris.fixpoint`) of the contractive operator `wpPreModeStop .div prog stop`. -/
def wpStop {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop) : WpCarrier Extra :=
  Iris.fixpoint (wpPreModeStop (Extra := Extra) .div prog stop)

theorem wpStop_unfold {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpStop (Extra := Extra) prog stop tid E pc =
      wpPreModeStop .div prog stop (wpStop prog stop) tid E pc := by
  unfold wpStop
  have h := Iris.fixpoint_unfold (f := ⟨wpPreModeStop (Extra := Extra) .div prog stop, inferInstance⟩)
  exact congrFun (congrFun (congrFun h tid) E) pc

theorem wpStop_loeb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIPropFor Extra}
    (h : iprop(▷ (∀ pc, P pc -∗ wpStop prog stop tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ wpStop prog stop tid E pc)) :
    ∀ pc, P pc ⊢ wpStop prog stop tid E pc := by
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(∀ pc, P pc -∗ wpStop prog stop tid E pc) :=
    mtU_loeb h
  intro pc
  exact Iris.BI.emp_sep.mpr.trans
    ((Iris.BI.sep_mono (hall.trans (Iris.BI.forall_elim pc)) .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpStop_mono {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop1 stop2 : MtState → List Arm64.Effect → Prop}
    (hstop : ∀ ms tr, stop1 ms tr → stop2 ms tr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpStop (Extra := Extra) prog stop1 tid E pc ⊢ wpStop prog stop2 tid E pc := by
  let IH : MtIPropFor Extra := iprop(∀ t e p, wpStop prog stop1 t e p -∗ wpStop prog stop2 t e p)
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(□ IH) := by
    refine mtU_loeb_pers ?_
    refine Iris.BI.forall_intro fun t => Iris.BI.forall_intro fun mask => Iris.BI.forall_intro fun p => ?_
    apply Iris.BI.wand_intro
    conv => rhs; rw [wpStop_unfold]
    unfold wpPreModeStop wpOneStepModeStop
    refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    cases hge : ms.shared.groupExit with
    | some st =>
      refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
      refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
      refine mtU_sep_pure_intro_l (Or.inl (by simp [hge])) ?_
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
      apply Iris.BI.wand_intro
      exact Iris.BI.sep_comm.mp.trans
        (mtU_sep_pure_elim_l fun ⟨_, hstep⟩ => False.elim (mtStep_not_of_groupExitU hge hstep))
    | none =>
      have hsi_eq : MtStateInterpStop (Extra := Extra) prog stop2 ms tr ⊢
          MtStateInterpStop prog stop1 ms tr := by
        unfold MtStateInterpStop
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun _ =>
            Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge])) .rfl))))
      have hsi_fwd : ∀ ms' tr',
          MtStateInterpStop (Extra := Extra) prog stop1 ms' tr' ⊢
            MtStateInterpStop prog stop2 ms' tr' := by
        intro ms' tr'
        unfold MtStateInterpStop
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.pure_mono fun h => ?_) .rfl))))
        rcases h with hrun | hs
        · exact Or.inl hrun
        · exact Or.inr (hstop ms'.ms tr' hs)
      have hpre :
          iprop(((▷ □ IH ∗ wpStop prog stop1 t mask p) ∗ MtStateInterpStop prog stop2 ms tr) ∗
                ⌜∀ ts, ms.threads t = some ts → ts.status = .Running → ts.pc = p ∧ ts.futexWait = none⌝) ⊢
            iprop((wpStop prog stop1 t mask p ∗ MtStateInterpStop prog stop1 ms tr ∗
                  ⌜∀ ts, ms.threads t = some ts → ts.status = .Running → ts.pc = p ∧ ts.futexWait = none⌝) ∗
                  ▷ □ IH) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp hsi_eq) .rfl).trans ?_
        refine (Iris.BI.sep_mono swap3U .rfl).trans ?_
        refine swap3U.trans ?_
        exact Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
      refine hpre.trans ?_
      have hunf :
          iprop(wpStop prog stop1 t mask p ∗ MtStateInterpStop prog stop1 ms tr ∗
                ⌜∀ ts, ms.threads t = some ts → ts.status = .Running → ts.pc = p ∧ ts.futexWait = none⌝) ⊢
            |={mask, ∅}=> (
              ⌜stop1 ms.ms tr⌝ ∨
              (⌜ThreadCanStepOrDoneU prog ms t⌝ ∗
               ∀ (os : Tid) (ms'_raw : MtState), ⌜liveOsTid ms t = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
                 ▷ ((£ 1 : MtIPropFor Extra) -∗
                   |={∅, mask}=> (∃ ms' : GhostMtState,
                     ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' t⌝ ∗
                     MtStateInterpStop prog stop1 ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                     threadContU .div (wpStop prog stop1) ms' t mask ∗
                     wokenRegsPoolU ms ms' t (ms.nextTid - 1) ∗
                     (if ms'.nextTid > ms.nextTid then threadContU .div (wpStop prog stop1) ms' ms.nextTid ⊤
                      else iprop(emp)))))) := by
        conv => lhs; rw [wpStop_unfold]
        unfold wpPreModeStop wpOneStepModeStop
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono (Iris.BI.wand_elim
          ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) ms).trans (Iris.BI.forall_elim tr))) .rfl).trans ?_
        exact Iris.BI.wand_elim .rfl
      refine (Iris.BI.sep_mono hunf .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
      refine sep_or_distrib_lU.trans (Iris.BI.or_mono
        (Iris.BI.sep_elim_left.trans (Iris.BI.pure_mono (hstop ms.ms tr))) ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
      apply Iris.BI.wand_intro
      refine swap3U.trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'_raw))) .rfl).trans ?_
      simp only [laterMode_div, lcMode_div]
      refine Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_)
      apply Iris.BI.wand_intro
      refine swap3U.trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
      refine sep_exists_elim_lU fun ms' => Iris.BI.exists_intro_trans ms' ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      have hcont_apply : ∀ tid' E',
          iprop(threadContU .div (wpStop prog stop1) ms' tid' E' ∗ □ IH) ⊢
            threadContU .div (wpStop prog stop2) ms' tid' E' := fun tid' E' => by
        unfold threadContU threadContOf
        cases threadNextU ms' tid' with
        | done => exact Iris.BI.sep_elim_left
        | runnable pc' =>
          refine (Iris.BI.sep_mono .rfl (Iris.BI.intuitionistically_elim.trans
            ((Iris.BI.forall_elim tid').trans ((Iris.BI.forall_elim E').trans (Iris.BI.forall_elim pc'))))).trans ?_
          exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
        | blocked pc' rb' =>
          apply Iris.BI.wand_intro
          refine swap3U.trans ?_
          refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
          refine (Iris.BI.sep_mono .rfl (Iris.BI.intuitionistically_elim.trans
            ((Iris.BI.forall_elim tid').trans ((Iris.BI.forall_elim E').trans (Iris.BI.forall_elim (pc' + 4#64)))))).trans ?_
          exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
      have hdup : iprop(□ IH) ⊢ iprop(□ IH ∗ □ IH) := Iris.BI.intuitionistically_sep_idem.mpr
      refine (Iris.BI.sep_mono .rfl hdup).trans ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono (hsi_fwd ms' _) ?_)
      have hre : ∀ A B C D : MtIPropFor Extra, iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
        fun _ _ _ _ => by
          calc iprop((_ ∗ _) ∗ (_ ∗ _))
              ⊢ iprop(_ ∗ (_ ∗ (_ ∗ _))) := Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ ((_ ∗ _) ∗ _)) := Iris.BI.sep_mono .rfl
                  (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))
            _ ⊢ iprop(_ ∗ (_ ∗ (_ ∗ _))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
            _ ⊢ iprop((_ ∗ _) ∗ (_ ∗ _)) := Iris.BI.sep_assoc.mpr
      refine (hre _ _ _ _).trans (Iris.BI.sep_mono (hcont_apply t mask) ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      split
      · exact hcont_apply ms.nextTid ⊤
      · exact Iris.BI.sep_elim_left
  have h1 := hall.trans (Iris.BI.intuitionistically_elim.trans
    ((Iris.BI.forall_elim tid).trans ((Iris.BI.forall_elim E).trans (Iris.BI.forall_elim pc))))
  exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono h1 .rfl).trans (Iris.BI.wand_elim .rfl))

/-- Zero-duplication embedding for general stopping predicates: `twpStop ⊢ wpStop`. -/
theorem twpStop_to_wpStop {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    twpStop (Extra := Extra) prog stop tid E pc ⊢ wpStop prog stop tid E pc :=
  twpStop_ind (fun t e p => by
    conv => rhs; rw [wpStop_unfold]
    exact wpPreModeStop_tot_to_div) tid E pc

/-- General unified mode-dispatched weakest precondition over an arbitrary stopping predicate:
    `.tot => twpStop`, `.div => wpStop`. -/
def wpModeStop {Extra : Nat → Iris.GFunctor} :
    WpMode → Arm64.Program → (MtState → List Arm64.Effect → Prop) → WpCarrier Extra
  | .tot => twpStop
  | .div => wpStop

@[simp] theorem wpModeStop_tot {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (stop : MtState → List Arm64.Effect → Prop) :
    wpModeStop (Extra := Extra) .tot prog stop = twpStop prog stop := by rfl

@[simp] theorem wpModeStop_div {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (stop : MtState → List Arm64.Effect → Prop) :
    wpModeStop (Extra := Extra) .div prog stop = wpStop prog stop := by rfl

theorem wpModeStop_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop1 stop2 : MtState → List Arm64.Effect → Prop}
    (hstop : ∀ ms tr, stop1 ms tr → stop2 ms tr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpModeStop (Extra := Extra) m prog stop1 tid E pc ⊢ wpModeStop m prog stop2 tid E pc := by
  cases m with
  | tot => exact twpStop_mono hstop tid E pc
  | div => exact wpStop_mono hstop tid E pc

theorem wpModeStop_here_fupd {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : P ⊢ ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
      MtStateInterpStop prog stop ms tr -∗
      ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
      |={E, ∅}=> ⌜stop ms.ms tr⌝) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  cases m with
  | tot => exact twpStop_here_fupd h
  | div => exact (twpStop_here_fupd h).trans twpStop_to_wpStop

theorem wpModeStop_here {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : P ⊢ ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
      MtStateInterpStop prog stop ms tr -∗
      ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
      |={E, E}=> (⌜stop ms.ms tr⌝ ∗ MtStateInterpStop prog stop ms tr)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  cases m with
  | tot => exact twpStop_here h
  | div => exact (twpStop_here h).trans twpStop_to_wpStop

/-- Total-correctness weakest precondition `twpGen`, specialized to `termStop Φ_exit`. -/
def twpGen {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) : WpCarrier Extra :=
  twpStop prog (termStop Φ_exit)

theorem twpGen_ind {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {W : WpCarrier Extra}
    (h : ∀ t e p, wpPreMode .tot prog Φ_exit W t e p ⊢ W t e p)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    twpGen prog Φ_exit tid E pc ⊢ W tid E pc :=
  twpStop_ind h tid E pc

theorem twpGen_fold {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpPreMode (Extra := Extra) .tot prog Φ_exit (twpGen prog Φ_exit) tid E pc ⊢
      twpGen prog Φ_exit tid E pc :=
  twpStop_fold

theorem twpGen_unfold {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    twpGen (Extra := Extra) prog Φ_exit tid E pc ⊢
      wpPreMode .tot prog Φ_exit (twpGen prog Φ_exit) tid E pc :=
  twpStop_unfold

theorem twpGen_mono {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ1 Φ2 : MtState → TermOutcome → List Arm64.Effect → Prop}
    (hΦ : ∀ ms term tr, Φ1 ms term tr → Φ2 ms term tr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    twpGen (Extra := Extra) prog Φ1 tid E pc ⊢ twpGen prog Φ2 tid E pc :=
  twpStop_mono (fun ms tr ⟨term, ht, hp⟩ => ⟨term, ht, hΦ ms term tr hp⟩) tid E pc

/-- Partial-correctness weakest precondition `wpGen`, specialized to `termStop Φ_exit`. -/
def wpGen {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) : WpCarrier Extra :=
  wpStop prog (termStop Φ_exit)

theorem wpGen_unfold {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpGen (Extra := Extra) prog Φ_exit tid E pc =
      wpPreMode .div prog Φ_exit (wpGen prog Φ_exit) tid E pc :=
  wpStop_unfold prog (termStop Φ_exit) tid E pc

theorem wpGen_loeb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIPropFor Extra}
    (h : iprop(▷ (∀ pc, P pc -∗ wpGen prog Φ_exit tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ wpGen prog Φ_exit tid E pc)) :
    ∀ pc, P pc ⊢ wpGen prog Φ_exit tid E pc :=
  wpStop_loeb h

theorem wpGen_mono {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ1 Φ2 : MtState → TermOutcome → List Arm64.Effect → Prop}
    (hΦ : ∀ ms term tr, Φ1 ms term tr → Φ2 ms term tr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpGen (Extra := Extra) prog Φ1 tid E pc ⊢ wpGen prog Φ2 tid E pc :=
  wpStop_mono (fun ms tr ⟨term, ht, hp⟩ => ⟨term, ht, hΦ ms term tr hp⟩) tid E pc

/-- Unified mode-dispatched weakest precondition: `.tot => twpGen`, `.div => wpGen`. -/
def wpMode {Extra : Nat → Iris.GFunctor} :
    WpMode → Arm64.Program → (MtState → TermOutcome → List Arm64.Effect → Prop) → WpCarrier Extra
  | .tot => twpGen
  | .div => wpGen

@[simp] theorem wpMode_tot {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) :
    wpMode (Extra := Extra) .tot prog Φ_exit = twpGen prog Φ_exit := by rfl

@[simp] theorem wpMode_div {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) :
    wpMode (Extra := Extra) .div prog Φ_exit = wpGen prog Φ_exit := by rfl

/-- Outcome-only total-correctness CPS weakest precondition (`twp`). -/
def twp {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ : TermOutcome → List Arm64.Effect → Prop) : WpCarrier Extra :=
  twpGen prog (fun _ t tr => Φ t tr)

/-- Outcome-only partial-correctness CPS weakest precondition (`wp`). -/
def wp {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ : TermOutcome → List Arm64.Effect → Prop) : WpCarrier Extra :=
  wpGen prog (fun _ t tr => Φ t tr)

theorem twpGen_eq {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) :
    twpGen (Extra := Extra) prog Φ_exit = twpStop prog (termStop Φ_exit) := by rfl

theorem wpGen_eq {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop) :
    wpGen (Extra := Extra) prog Φ_exit = wpStop prog (termStop Φ_exit) := by rfl

theorem twp_eq {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ : TermOutcome → List Arm64.Effect → Prop) :
    twp (Extra := Extra) prog Φ = twpGen prog (fun _ t tr => Φ t tr) := by rfl

theorem wp_eq {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program) (Φ : TermOutcome → List Arm64.Effect → Prop) :
    wp (Extra := Extra) prog Φ = wpGen prog (fun _ t tr => Φ t tr) := by rfl

/-- Zero-duplication embedding: every total-correctness `twpGen` proof immediately entails `wpGen`. -/
theorem twpGen_to_wpGen {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    twpGen (Extra := Extra) prog Φ_exit tid E pc ⊢ wpGen prog Φ_exit tid E pc :=
  twpStop_to_wpStop

/-- Zero-duplication embedding for outcome-only WPs: `twp ⊢ wp`. -/
theorem twp_to_wp {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ : TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    twp (Extra := Extra) prog Φ tid E pc ⊢ wp prog Φ tid E pc :=
  twpGen_to_wpGen

theorem wpMode_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ1 Φ2 : MtState → TermOutcome → List Arm64.Effect → Prop}
    (hΦ : ∀ ms term tr, Φ1 ms term tr → Φ2 ms term tr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpMode (Extra := Extra) m prog Φ1 tid E pc ⊢ wpMode m prog Φ2 tid E pc := by
  cases m with
  | tot => exact twpGen_mono hΦ tid E pc
  | div => exact wpGen_mono hΦ tid E pc

/-! ## 4. Unified Structural & One-Step Rules (`wpStepModeStop`, `wpStepMode`, `wpOneStepMode`) -/

/-- General one-step modality over an arbitrary stopping predicate `stop`. -/
def wpStepModeStop {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (next : WpCarrier Extra) : MtIPropFor Extra :=
  wpPreModeStop m prog stop next tid E pc

/-- One-step modality specialized to `termStop Φ_exit` and continuation carrier `next`. -/
def wpStepMode {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (next : WpCarrier Extra) : MtIPropFor Extra :=
  wpStepModeStop m prog (termStop Φ_exit) tid E pc next

theorem wpStepModeStop_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program) (stop : MtState → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) (next : WpCarrier Extra) :
    wpStepModeStop (Extra := Extra) m prog stop tid E pc next =
      wpPreModeStop m prog stop next tid E pc := by rfl

theorem wpStepMode_eq {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) (next : WpCarrier Extra) :
    wpStepMode (Extra := Extra) m prog Φ_exit tid E pc next =
      wpPreMode m prog Φ_exit next tid E pc := by rfl

theorem wpStepModeStop_to_wpModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpStepModeStop (Extra := Extra) m prog stop tid E pc (wpModeStop m prog stop) ⊢
      wpModeStop m prog stop tid E pc := by
  cases m with
  | tot => exact twpStop_fold
  | div =>
    change wpPreModeStop .div prog stop (wpStop prog stop) tid E pc ⊢ wpStop prog stop tid E pc
    conv => rhs; rw [wpStop_unfold]

theorem wpModeStop_to_wpStepModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpModeStop (Extra := Extra) m prog stop tid E pc ⊢
      wpStepModeStop m prog stop tid E pc (wpModeStop m prog stop) := by
  cases m with
  | tot => exact twpStop_unfold
  | div =>
    change wpStop prog stop tid E pc ⊢ wpPreModeStop .div prog stop (wpStop prog stop) tid E pc
    conv => lhs; rw [wpStop_unfold]

theorem wpStepMode_to_wpMode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpStepMode (Extra := Extra) m prog Φ_exit tid E pc (wpMode m prog Φ_exit) ⊢
      wpMode m prog Φ_exit tid E pc := by
  cases m with
  | tot => exact twpGen_fold
  | div =>
    change wpPreMode .div prog Φ_exit (wpGen prog Φ_exit) tid E pc ⊢ wpGen prog Φ_exit tid E pc
    conv => rhs; rw [wpGen_unfold]

theorem wpMode_to_wpStepMode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpMode (Extra := Extra) m prog Φ_exit tid E pc ⊢
      wpStepMode m prog Φ_exit tid E pc (wpMode m prog Φ_exit) := by
  cases m with
  | tot => exact twpGen_unfold
  | div =>
    change wpGen prog Φ_exit tid E pc ⊢ wpPreMode .div prog Φ_exit (wpGen prog Φ_exit) tid E pc
    conv => lhs; rw [wpGen_unfold]

theorem wpStepModeStop_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    wpStepModeStop .tot prog stop tid E pc W ⊢ wpStepModeStop .div prog stop tid E pc W :=
  wpPreModeStop_tot_to_div

theorem wpStepMode_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    wpStepMode .tot prog Φ_exit tid E pc W ⊢ wpStepMode .div prog Φ_exit tid E pc W :=
  wpStepModeStop_tot_to_div

theorem wpStepModeStop_tot_to_mode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    wpStepModeStop .tot prog stop tid E pc W ⊢ wpStepModeStop m prog stop tid E pc W := by
  cases m with
  | tot => exact .rfl
  | div => exact wpStepModeStop_tot_to_div

theorem wpStepMode_tot_to_mode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    wpStepMode .tot prog Φ_exit tid E pc W ⊢ wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_tot_to_mode

theorem wpOneStepModeStop_tot_to_mode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStop .tot prog stop childWp tid E pc Post ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  cases m with
  | tot => exact .rfl
  | div => exact wpOneStepModeStop_tot_to_div

theorem wpOneStepMode_tot_to_mode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepMode .tot prog Φ_exit childWp tid E pc Post ⊢
      wpOneStepMode m prog Φ_exit childWp tid E pc Post :=
  wpOneStepModeStop_tot_to_mode

private theorem wpOneStepModeStop_apply_ms {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} (ms : GhostMtState) (tr : List Arm64.Effect) :
    iprop((wpOneStepModeStop m prog stop childWp tid E pc Post ∗ MtStateInterpStop prog stop ms tr) ∗
          ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝) ⊢
      |={E, ∅}=> (
        ⌜stop ms.ms tr⌝ ∨
        (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
         ∀ (os : Tid) (ms'_raw : MtState), ⌜liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
           laterMode m iprop(lcMode m -∗
             |={∅, E}=> (∃ ms' : GhostMtState,
               ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
               MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
               Post (threadNextU ms' tid) ∗
               wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
               (if ms'.nextTid > ms.nextTid then threadContU m childWp ms' ms.nextTid ⊤
                else iprop(emp)))))) := by
  unfold wpOneStepModeStop
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim
    ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) ms).trans (Iris.BI.forall_elim tr))) .rfl).trans ?_
  exact Iris.BI.wand_elim .rfl

theorem wpOneStepModeStop_frame_r {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} {R : MtIPropFor Extra} :
    iprop(wpOneStepModeStop m prog stop childWp tid E pc Post ∗ R) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc (fun tn => iprop(Post tn ∗ R)) := by
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono swap3U .rfl).trans swap3U).trans ?_
  refine (Iris.BI.sep_mono (wpOneStepModeStop_apply_ms ms tr) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_or_distrib_lU.trans (Iris.BI.or_mono Iris.BI.sep_elim_left ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine swap3U.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'_raw))) .rfl).trans ?_
  refine (Iris.BI.sep_mono .rfl laterMode_intro).trans (laterMode_sep.trans (laterMode_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3U.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_exists_elim_lU fun ms' => Iris.BI.exists_intro_trans ms' ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  exact swap3U

theorem wpOneStepMode_frame_r {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} {R : MtIPropFor Extra} :
    iprop(wpOneStepMode m prog Φ_exit childWp tid E pc Post ∗ R) ⊢
      wpOneStepMode m prog Φ_exit childWp tid E pc (fun tn => iprop(Post tn ∗ R)) :=
  wpOneStepModeStop_frame_r

theorem wpOneStepModeStop_fupd_open {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|={E1, E2}=> wpOneStepModeStop m prog stop childWp tid E2 pc (fun tn => iprop(|={E2, E1}=> Post tn))) ⊢
      wpOneStepModeStop m prog stop childWp tid E1 pc Post := by
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_mono fupd_frame_r .rfl).trans (fupd_frame_r.trans ((fupd_mono ?_).trans fupd_trans))
  refine (wpOneStepModeStop_apply_ms ms tr).trans (fupd_mono (Iris.BI.or_mono .rfl (Iris.BI.sep_mono .rfl ?_)))
  refine Iris.BI.forall_intro fun os => (Iris.BI.forall_elim os).trans ?_
  refine Iris.BI.forall_intro fun ms'_raw => (Iris.BI.forall_elim ms'_raw).trans ?_
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans (laterMode_mono (Iris.BI.wand_mono .rfl ((fupd_mono ?_).trans fupd_trans)))
  refine Iris.BI.exists_elim fun ms' => ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl fupd_frame_r |>.trans fupd_frame_l)).trans ?_
  exact fupd_frame_l.trans (fupd_mono (Iris.BI.exists_intro_trans ms' .rfl))

theorem wpOneStepMode_fupd_open {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|={E1, E2}=> wpOneStepMode m prog Φ_exit childWp tid E2 pc (fun tn => iprop(|={E2, E1}=> Post tn))) ⊢
      wpOneStepMode m prog Φ_exit childWp tid E1 pc Post :=
  wpOneStepModeStop_fupd_open

/-- Frame a `▷ R` across a `.div` `wpOneStepModeStop`, stripping the `▷` after the step. -/
theorem wpOneStepModeStop_div_later_frame {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} {R : MtIPropFor Extra} :
    iprop(wpOneStepModeStop (Extra := Extra) .div prog stop childWp tid E pc Post ∗ ▷ R) ⊢
      wpOneStepModeStop .div prog stop childWp tid E pc (fun tn => iprop(Post tn ∗ R)) := by
  unfold wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono swap3U .rfl).trans swap3U).trans ?_
  refine (Iris.BI.sep_mono
    (((Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans
      (Iris.BI.wand_elim .rfl)) .rfl).trans (Iris.BI.wand_elim .rfl))) .rfl).trans ?_
  refine fupd_frame_r.trans (fupd_mono ?_)
  refine Iris.BI.sep_or_right.mp.trans (Iris.BI.or_mono (Iris.BI.sep_elim_left (PROP := MtIPropFor Extra)) ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine swap3U.trans ?_
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'_raw)) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
  simp only [laterMode_div]
  refine Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_)
  apply Iris.BI.wand_intro
  refine swap3U.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_exists_elim_lU fun ms' => Iris.BI.exists_intro_trans ms' ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  exact swap3U

/-- Perform a state-preserving basic update against `ownMtStateAuth ms` before any `wpOneStepModeStop`. -/
theorem wpOneStepModeStop_bupd_state {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (h : ∀ ms : GhostMtState,
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ P) ⊢
        |==> iprop(ownMtStateAuth ms ∗ wpOneStepModeStop m prog stop childWp tid E pc Post)) :
    P ⊢ wpOneStepModeStop m prog stop childWp tid E pc Post := by
  unfold wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hpull : ∀ A B C D : MtIPropFor Extra,
      iprop((A ∗ (B ∗ C)) ∗ D) ⊢ iprop((B ∗ A) ∗ (C ∗ D)) := fun A B C D => by
    calc iprop((A ∗ (B ∗ C)) ∗ D)
        ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      _ ⊢ iprop(((B ∗ A) ∗ C) ∗ D) := Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl) .rfl
      _ ⊢ iprop((B ∗ A) ∗ (C ∗ D)) := Iris.BI.sep_assoc.mp
  unfold MtStateInterpStop
  refine (hpull _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono ((h ms).trans (bupd_fupd (E := E))) .rfl).trans (fupd_frame_r.trans ?_)
  refine (fupd_mono ?_).trans fupd_trans
  have hput : ∀ B W C D : MtIPropFor Extra,
      iprop((B ∗ W) ∗ (C ∗ D)) ⊢ iprop((W ∗ (B ∗ C)) ∗ D) := fun B W C D => by
    calc iprop((B ∗ W) ∗ (C ∗ D))
        ⊢ iprop((W ∗ B) ∗ (C ∗ D)) := Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
      _ ⊢ iprop(((W ∗ B) ∗ C) ∗ D) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop((W ∗ (B ∗ C)) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
  refine (hput _ _ _ _).trans ?_
  exact (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans
    (Iris.BI.wand_elim .rfl)) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Derive any `wpOneStepModeStop` when `P` contradicts the authoritative `MtState`. -/
theorem wpOneStepModeStop_of_state_false {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (h : ∀ ms : GhostMtState, iprop(ownMtStateAuth (Extra := Extra) ms ∗ P) ⊢ (⌜False⌝ : MtIPropFor Extra)) :
    P ⊢ wpOneStepModeStop m prog stop childWp tid E pc Post := by
  refine wpOneStepModeStop_bupd_state fun ms => ?_
  exact (h ms).trans (Iris.BI.pure_elim' False.elim)

/-- One-step WP with an extra pure memory precondition `Pmem ms.shared.mem` observed at the
    current authoritative state before stepping. -/
def wpOneStepModeStopMem {Extra : Nat → Iris.GFunctor}
    (m : WpMode) (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (childWp : WpCarrier Extra) (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Pmem : Memory → Prop) (Post : ThreadNextU → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∀ ms : GhostMtState, ∀ tr : List Arm64.Effect,
    MtStateInterpStop prog stop ms tr -∗
    ⌜Pmem ms.shared.mem⌝ -∗
    ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ -∗
    |={E,∅}=> (
      ⌜stop ms.ms tr⌝ ∨
      (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
       ∀ (os : Tid) (ms'_raw : MtState), ⌜liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
         laterMode m iprop(lcMode m -∗ |={∅,E}=> (∃ ms' : GhostMtState,
           ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
           MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
           Post (threadNextU ms' tid) ∗
           wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
           (if ms'.nextTid > ms.nextTid then threadContU m childWp ms' ms.nextTid ⊤ else iprop(emp)))))))

theorem wpOneStepModeStopMem_true_to_base {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStopMem m prog stop childWp tid E pc (fun _ => True) Post ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  unfold wpOneStepModeStopMem wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
  refine (Iris.BI.sep_mono ((mtU_sep_pure_intro_l trivial .rfl).trans
    (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))) .rfl).trans ?_
  exact Iris.BI.wand_elim .rfl

theorem wpOneStepModeStopMem_bupd_left {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Post : ThreadNextU → MtIPropFor Extra} :
    (|==> wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post) ⊢
      wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post := by
  unfold wpOneStepModeStopMem
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr =>
    Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  refine ((Iris.BI.sep_mono (Iris.BI.sep_mono Iris.bupd_frame_right .rfl) .rfl).trans
    ((Iris.BI.sep_mono Iris.bupd_frame_right .rfl).trans Iris.bupd_frame_right)).trans ?_
  refine (bupd_fupd (E := E)).trans ((fupd_mono ?_).trans fupd_trans)
  exact (Iris.BI.sep_mono (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl) .rfl).trans
    ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpOneStepModeStopMem_bupd_state {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pmem Pmem' : Memory → Prop} {P : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (h : ∀ ms : GhostMtState, Pmem ms.shared.mem →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ P) ⊢
        |==> iprop(ownMtStateAuth ms ∗ ⌜Pmem' ms.shared.mem⌝ ∗
                   wpOneStepModeStopMem m prog stop childWp tid E pc Pmem' Post)) :
    P ⊢ wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post := by
  unfold wpOneStepModeStopMem
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr =>
    Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  have hpullPm : ∀ A B C D : MtIPropFor Extra,
      iprop(((A ∗ B) ∗ C) ∗ D) ⊢ iprop(C ∗ ((A ∗ B) ∗ D)) := fun A B C D => by
    calc iprop(((A ∗ B) ∗ C) ∗ D)
        ⊢ iprop((C ∗ (A ∗ B)) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
      _ ⊢ iprop(C ∗ ((A ∗ B) ∗ D)) := Iris.BI.sep_assoc.mp
  refine (hpullPm _ _ _ _).trans (mtU_sep_pure_elim_l fun hPm => ?_)
  have hpull : ∀ A B C D : MtIPropFor Extra,
      iprop((A ∗ (B ∗ C)) ∗ D) ⊢ iprop((B ∗ A) ∗ (C ∗ D)) := fun A B C D => by
    calc iprop((A ∗ (B ∗ C)) ∗ D)
        ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      _ ⊢ iprop(((B ∗ A) ∗ C) ∗ D) := Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl) .rfl
      _ ⊢ iprop((B ∗ A) ∗ (C ∗ D)) := Iris.BI.sep_assoc.mp
  unfold MtStateInterpStop
  refine (hpull _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono ((h ms hPm).trans (bupd_fupd (E := E))) .rfl).trans (fupd_frame_r.trans ?_)
  refine (fupd_mono ?_).trans fupd_trans
  have hput : ∀ B Q W C D : MtIPropFor Extra,
      iprop((B ∗ Q ∗ W) ∗ (C ∗ D)) ⊢ iprop(((W ∗ (B ∗ C)) ∗ Q) ∗ D) := fun B Q W C D => by
    calc iprop((B ∗ Q ∗ W) ∗ (C ∗ D))
        ⊢ iprop(((B ∗ Q) ∗ W) ∗ (C ∗ D)) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      _ ⊢ iprop((W ∗ (B ∗ Q)) ∗ (C ∗ D)) := Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
      _ ⊢ iprop(W ∗ ((B ∗ Q) ∗ (C ∗ D))) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop(W ∗ (B ∗ (Q ∗ (C ∗ D)))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
      _ ⊢ iprop(W ∗ (B ∗ ((C ∗ Q) ∗ D))) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
              (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
      _ ⊢ iprop(W ∗ (B ∗ (C ∗ (Q ∗ D)))) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
      _ ⊢ iprop(W ∗ ((B ∗ C) ∗ (Q ∗ D))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
      _ ⊢ iprop((W ∗ (B ∗ C)) ∗ (Q ∗ D)) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(((W ∗ (B ∗ C)) ∗ Q) ∗ D) := Iris.BI.sep_assoc.mpr
  refine (hput _ _ _ _ _).trans ?_
  exact (Iris.BI.sep_mono (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl) .rfl).trans
    ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpOneStepModeStopMem_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Post1 Post2 : ThreadNextU → MtIPropFor Extra}
    (hpost : ∀ tn, Post1 tn ⊢ Post2 tn) :
    wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post1 ⊢
      wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post2 := by
  unfold wpOneStepModeStopMem
  refine Iris.BI.forall_mono fun ms => Iris.BI.forall_mono fun tr =>
    Iris.BI.wand_mono .rfl (Iris.BI.wand_mono .rfl (Iris.BI.wand_mono .rfl (fupd_mono (Iris.BI.or_mono .rfl ?_))))
  refine Iris.BI.sep_mono .rfl (Iris.BI.forall_mono fun os => Iris.BI.forall_mono fun ms'_raw => Iris.BI.wand_mono .rfl ?_)
  exact laterMode_mono (Iris.BI.wand_mono .rfl (fupd_mono (Iris.BI.exists_mono fun ms' =>
    Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (hpost _) .rfl)))))

theorem wpOneStepModeStopMem_frame_r {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Post : ThreadNextU → MtIPropFor Extra} {R : MtIPropFor Extra} :
    iprop(wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post ∗ R) ⊢
      wpOneStepModeStopMem m prog stop childWp tid E pc Pmem (fun tn => iprop(Post tn ∗ R)) := by
  unfold wpOneStepModeStopMem
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr =>
    Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  have hre : ∀ W R' S M P' : MtIPropFor Extra,
      iprop((((W ∗ R') ∗ S) ∗ M) ∗ P') ⊢ iprop((((W ∗ S) ∗ M) ∗ P') ∗ R') := fun W R' S M P' => by
    calc iprop((((W ∗ R') ∗ S) ∗ M) ∗ P')
        ⊢ iprop((((W ∗ S) ∗ R') ∗ M) ∗ P') :=
            Iris.BI.sep_mono (Iris.BI.sep_mono swap3U .rfl) .rfl
      _ ⊢ iprop((((W ∗ S) ∗ M) ∗ R') ∗ P') := Iris.BI.sep_mono swap3U .rfl
      _ ⊢ iprop((((W ∗ S) ∗ M) ∗ P') ∗ R') := swap3U
  refine (hre _ _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono
    ((Iris.BI.sep_mono (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))) .rfl).trans ?_
  refine fupd_frame_r.trans (fupd_mono ?_)
  refine (Iris.BI.sep_or_right (PROP := MtIPropFor Extra)).mp.trans
    (Iris.BI.or_elim (Iris.BI.sep_elim_left.trans Iris.BI.or_intro_l) ?_)
  refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine swap3U.trans ?_
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'_raw)) .rfl).trans
    (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
  refine (Iris.BI.sep_mono .rfl laterMode_intro).trans (laterMode_sep.trans (laterMode_mono ?_))
  apply Iris.BI.wand_intro
  refine swap3U.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
  refine sep_exists_elim_lU fun ms' => Iris.BI.exists_intro_trans ms' ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  exact swap3U

theorem wpOneStepModeStopMem_tot_to_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStopMem .tot prog stop childWp tid E pc Pmem Post ⊢
      wpOneStepModeStopMem .div prog stop childWp tid E pc Pmem Post := by
  unfold wpOneStepModeStopMem
  refine Iris.BI.forall_mono fun ms => Iris.BI.forall_mono fun tr =>
    Iris.BI.wand_mono .rfl (Iris.BI.wand_mono .rfl (Iris.BI.wand_mono .rfl (fupd_mono (Iris.BI.or_mono .rfl ?_))))
  refine Iris.BI.sep_mono .rfl (Iris.BI.forall_mono fun os => Iris.BI.forall_mono fun ms'_raw => Iris.BI.wand_mono .rfl ?_)
  simp only [laterMode_tot, laterMode_div]
  refine Iris.BI.later_intro.trans (Iris.BI.later_mono (Iris.BI.wand_intro ?_))
  refine Iris.BI.sep_elim_left.trans ?_
  refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.wand_elim .rfl)).trans (fupd_mono ?_)
  refine Iris.BI.exists_mono fun ms' => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)))
  split
  · exact threadContU_tot_to_div childWp ms' ms.nextTid ⊤
  · exact .rfl

/-- Observe the authoritative `GhostMtState` inside `wpStop` without unfolding the WP core. -/
theorem wpStop_observe_state {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : ∀ ms : GhostMtState,
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ P) ⊢
        |==> iprop(ownMtStateAuth ms ∗ wpStop prog stop tid E pc)) :
    P ⊢ wpStop prog stop tid E pc := by
  conv => rhs; rw [wpStop_unfold]
  refine wpOneStepModeStop_bupd_state fun ms => ?_
  refine (h ms).trans (Iris.BIUpdate.mono (Iris.BI.sep_mono .rfl ?_))
  conv => lhs; rw [wpStop_unfold]
  exact .rfl

/-- Mint persistent `tpidrOwn .discarded tp` (`ownMtFrag (atTid tid (fragTpidr .discard tp))`)
    on demand for any thread `tid` inside `wpStop` by reading `ts.tpidrEl0` from `MtStateInterpStop`. -/
theorem wpStop_open_tpidr_discarded {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : ∀ tp : BitVec 64,
      iprop(P ∗ ownMtFrag (Extra := Extra) (atTid tid (fragTpidr .discard tp))) ⊢
        wpStop prog stop tid E pc) :
    P ⊢ wpStop prog stop tid E pc := by
  conv => rhs; rw [wpStop_unfold]
  unfold wpPreModeStop wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  cases hge : ms.shared.groupExit with
  | some st =>
    refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
    refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
    refine mtU_sep_pure_intro_l (Or.inl (by simp [hge])) ?_
    refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
    exact Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨_, hstep⟩ =>
      False.elim (mtStep_not_of_groupExitU hge hstep))
  | none =>
    have hts_opt : ms.threads tid = none ∨ ∃ ts, ms.threads tid = some ts := by
      cases h : ms.threads tid with
      | none => exact Or.inl rfl
      | some ts => exact Or.inr ⟨ts, rfl⟩
    rcases hts_opt with hts | ⟨ts, hts⟩
    · refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
      refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
      refine mtU_sep_pure_intro_l (Or.inr (Or.inl (by simp [hts]))) ?_
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
      exact Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨hlive, _⟩ => by
        rw [liveOsTid_none_of_threads_none hts] at hlive; cases hlive)
    · have hpull : ∀ A B C D : MtIPropFor Extra,
          iprop((A ∗ (B ∗ C)) ∗ D) ⊢ iprop((B ∗ A) ∗ (C ∗ D)) := fun A B C D => by
        calc iprop((A ∗ (B ∗ C)) ∗ D)
            ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
          _ ⊢ iprop(((B ∗ A) ∗ C) ∗ D) := Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl) .rfl
          _ ⊢ iprop((B ∗ A) ∗ (C ∗ D)) := Iris.BI.sep_assoc.mp
      unfold MtStateInterpStop
      refine (hpull _ _ _ _).trans ?_
      have hmint :
          iprop(ownMtStateAuth (Extra := Extra) ms ∗ P) ⊢
            |==> iprop(ownMtStateAuth ms ∗ wpStop prog stop tid E pc) := by
        refine (Iris.BI.sep_mono (ownMtStateAuth_bupd_tpidr_discarded hts) .rfl).trans ?_
        refine Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_)
        exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (h ts.tpidrEl0)))
      refine (Iris.BI.sep_mono (hmint.trans (bupd_fupd (E := E))) .rfl).trans (fupd_frame_r.trans ?_)
      refine (fupd_mono ?_).trans fupd_trans
      have hput : ∀ B W C D : MtIPropFor Extra,
          iprop((B ∗ W) ∗ (C ∗ D)) ⊢ iprop((W ∗ (B ∗ C)) ∗ D) := fun B W C D => by
        calc iprop((B ∗ W) ∗ (C ∗ D))
            ⊢ iprop((W ∗ B) ∗ (C ∗ D)) := Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
          _ ⊢ iprop(((W ∗ B) ∗ C) ∗ D) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((W ∗ (B ∗ C)) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
      refine (hput _ _ _ _).trans ?_
      conv => lhs; rw [wpStop_unfold]
      unfold wpPreModeStop wpOneStepModeStop
      exact (Iris.BI.sep_mono ((Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl).trans
        (Iris.BI.wand_elim .rfl)) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem fupd_wpOneStepModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|={E, E}=> wpOneStepModeStop m prog stop childWp tid E pc Post) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post :=
  (fupd_mono (wpOneStepModeStop_mono (fun _ _ _ => .rfl) (fun _ => fupd_intro))).trans
    wpOneStepModeStop_fupd_open

theorem fupd_wpOneStepMode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|={E, E}=> wpOneStepMode m prog Φ_exit childWp tid E pc Post) ⊢
      wpOneStepMode m prog Φ_exit childWp tid E pc Post :=
  fupd_wpOneStepModeStop

theorem fupd_wpStepModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    iprop(|={E, E}=> wpStepModeStop m prog stop tid E pc W) ⊢ wpStepModeStop m prog stop tid E pc W :=
  fupd_wpOneStepModeStop

theorem fupd_wpStepMode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    iprop(|={E, E}=> wpStepMode m prog Φ_exit tid E pc W) ⊢ wpStepMode m prog Φ_exit tid E pc W :=
  fupd_wpStepModeStop

theorem bupd_wpStepModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    iprop(|==> wpStepModeStop m prog stop tid E pc W) ⊢ wpStepModeStop m prog stop tid E pc W :=
  bupd_fupd.trans fupd_wpStepModeStop

theorem bupd_wpStepMode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    iprop(|==> wpStepMode m prog Φ_exit tid E pc W) ⊢ wpStepMode m prog Φ_exit tid E pc W :=
  bupd_wpStepModeStop

theorem wpModeStop_fupd {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|={E, E}=> wpModeStop (Extra := Extra) m prog stop tid E pc) ⊢
      wpModeStop m prog stop tid E pc :=
  (fupd_mono wpModeStop_to_wpStepModeStop).trans (fupd_wpStepModeStop.trans wpStepModeStop_to_wpModeStop)

theorem wpMode_fupd {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|={E, E}=> wpMode (Extra := Extra) m prog Φ_exit tid E pc) ⊢
      wpMode m prog Φ_exit tid E pc :=
  (fupd_mono wpMode_to_wpStepMode).trans (fupd_wpStepMode.trans wpStepMode_to_wpMode)

theorem bupd_wpModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|==> wpModeStop (Extra := Extra) m prog stop tid E pc) ⊢
      wpModeStop m prog stop tid E pc :=
  bupd_fupd.trans wpModeStop_fupd

theorem bupd_wpMode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|==> wpMode (Extra := Extra) m prog Φ_exit tid E pc) ⊢
      wpMode m prog Φ_exit tid E pc :=
  bupd_fupd.trans wpMode_fupd

theorem wpModeStop_mask_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64}
    (hsub : E1 ⊆ E2) :
    wpModeStop (Extra := Extra) m prog stop tid E1 pc ⊢ wpModeStop m prog stop tid E2 pc := by
  cases m with
  | tot =>
    let W : WpCarrier Extra := fun t e1 p =>
      iprop(∀ e2 : CoPset, ⌜e1 ⊆ e2⌝ -∗ twpStop prog stop t e2 p)
    have hind : ∀ t e1 p, wpPreModeStop .tot prog stop W t e1 p ⊢ W t e1 p := by
      intro t e1 p
      refine Iris.BI.forall_intro fun e2 => ?_
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hsub' => ?_)
      refine Iris.BI.Entails.trans ?_ twpStop_fold
      have hopen :
          wpPreModeStop .tot prog stop W t e1 p ⊢
            iprop(|={e2, e1}=> (wpPreModeStop .tot prog stop W t e1 p ∗ |={e1, e2}=> emp)) := by
        refine Iris.BI.sep_emp.mpr.trans ?_
        refine (Iris.BI.sep_mono .rfl (fupd_mask_subseteq hsub')).trans fupd_frame_l
      refine hopen.trans ((fupd_mono ?_).trans wpOneStepModeStop_fupd_open)
      refine wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun t' e' p' => ?_) (fun tn => ?_))
      · refine Iris.BI.sep_emp.mpr.trans ?_
        refine (Iris.BI.sep_mono (Iris.BI.forall_elim e')
          (Iris.BI.pure_intro (φ := e' ⊆ e') (fun _ h => h))).trans ?_
        exact Iris.BI.wand_elim .rfl
      · refine Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans (fupd_mono (Iris.BI.emp_sep.mp.trans ?_)))
        cases tn with
        | done => exact .rfl
        | runnable pc' =>
          refine Iris.BI.sep_emp.mpr.trans ?_
          refine (Iris.BI.sep_mono (Iris.BI.forall_elim e2) (Iris.BI.pure_intro hsub')).trans ?_
          exact Iris.BI.wand_elim .rfl
        | blocked _ _ => exact .rfl
    have h1 := twpStop_ind hind tid E1 pc
    exact Iris.BI.sep_emp.mpr.trans
      ((Iris.BI.sep_mono (h1.trans (Iris.BI.forall_elim E2)) (Iris.BI.pure_intro hsub)).trans
        (Iris.BI.wand_elim .rfl))
  | div =>
    let IH : MtIPropFor Extra :=
      iprop(∀ (t : Tid) (e1 e2 : CoPset) (p : BitVec 64),
        ⌜e1 ⊆ e2⌝ -∗ wpStop prog stop t e1 p -∗ wpStop prog stop t e2 p)
    have hall : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(□ IH) := by
      refine mtU_loeb_pers ?_
      refine Iris.BI.forall_intro fun t => Iris.BI.forall_intro fun e1 =>
        Iris.BI.forall_intro fun e2 => Iris.BI.forall_intro fun p => ?_
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hsub' => ?_)
      apply Iris.BI.wand_intro
      conv => rhs; rw [wpStop_unfold]
      unfold wpPreModeStop
      have hopen :
          iprop(▷ □ IH ∗ wpStop prog stop t e1 p) ⊢
            iprop(|={e2, e1}=> (wpOneStepModeStop .div prog stop (wpStop prog stop) t e1 p
              (threadContOf .div (wpStop prog stop) t e1) ∗ (▷ □ IH ∗ |={e1, e2}=> emp))) := by
        have hunf : wpStop (Extra := Extra) prog stop t e1 p ⊢
            wpOneStepModeStop .div prog stop (wpStop prog stop) t e1 p
              (threadContOf .div (wpStop prog stop) t e1) := by
          conv => lhs; rw [wpStop_unfold]
          exact .rfl
        refine (Iris.BI.sep_mono .rfl hunf).trans ?_
        refine Iris.BI.sep_comm.mp.trans ?_
        refine Iris.BI.sep_emp.mpr.trans ?_
        exact ((Iris.BI.sep_mono .rfl (fupd_mask_subseteq hsub')).trans fupd_frame_l).trans
          (fupd_mono Iris.BI.sep_assoc.mp)
      refine hopen.trans ((fupd_mono ?_).trans wpOneStepModeStop_fupd_open)
      -- Frame `▷ □ IH ∗ |={e1, e2}=> emp` across the `.div` step (stripping `▷` on `□ IH`)!
      refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono swap3U .rfl).trans swap3U).trans ?_
      refine (Iris.BI.sep_mono (wpOneStepModeStop_apply_ms ms tr) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
      refine sep_or_distrib_lU.trans (Iris.BI.or_mono Iris.BI.sep_elim_left ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
      apply Iris.BI.wand_intro
      refine swap3U.trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) os).trans (Iris.BI.forall_elim ms'_raw))) .rfl).trans ?_
      simp only [laterMode_div, lcMode_div]
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.later_intro |>.trans Iris.BI.later_sep.mpr)).trans ?_
      refine Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_)
      apply Iris.BI.wand_intro
      refine swap3U.trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (fupd_frame_r.trans (fupd_mono ?_))
      refine sep_exists_elim_lU fun ms' => Iris.BI.exists_intro_trans ms' ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine swap3U.trans (Iris.BI.sep_mono ?_ .rfl)
      have happly_tn :
          iprop(threadContOf .div (wpStop prog stop) t e1 (threadNextU ms' t) ∗ □ IH) ⊢
            threadContOf .div (wpStop prog stop) t e2 (threadNextU ms' t) := by
        cases threadNextU ms' t with
        | done => exact Iris.BI.sep_elim_left
        | runnable pc' =>
          have helim : iprop(□ IH) ⊢ iprop(wpStop prog stop t e1 pc' -∗ wpStop prog stop t e2 pc') := by
            refine Iris.BI.intuitionistically_elim.trans ?_
            refine ((Iris.BI.forall_elim t).trans ((Iris.BI.forall_elim e1).trans
              ((Iris.BI.forall_elim e2).trans (Iris.BI.forall_elim pc')))).trans ?_
            exact Iris.BI.sep_emp.mpr.trans
              ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hsub')).trans (Iris.BI.wand_elim .rfl))
          exact (Iris.BI.sep_mono .rfl helim).trans (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))
        | blocked pc' rb' =>
          apply Iris.BI.wand_intro
          refine (swap3U.trans (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)).trans ?_
          have helim : iprop(□ IH) ⊢
              iprop(wpStop prog stop t e1 (pc' + 4#64) -∗ wpStop prog stop t e2 (pc' + 4#64)) := by
            refine Iris.BI.intuitionistically_elim.trans ?_
            refine ((Iris.BI.forall_elim t).trans ((Iris.BI.forall_elim e1).trans
              ((Iris.BI.forall_elim e2).trans (Iris.BI.forall_elim (pc' + 4#64))))).trans ?_
            exact Iris.BI.sep_emp.mpr.trans
              ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hsub')).trans (Iris.BI.wand_elim .rfl))
          exact (Iris.BI.sep_mono .rfl helim).trans (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono happly_tn .rfl).trans ?_
      exact Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))
    have h1 := hall.trans (Iris.BI.intuitionistically_elim.trans
      ((Iris.BI.forall_elim tid).trans ((Iris.BI.forall_elim E1).trans
        ((Iris.BI.forall_elim E2).trans (Iris.BI.forall_elim pc)))))
    have h2 : (iprop(emp) : MtIPropFor Extra) ⊢
        iprop(wpStop prog stop tid E1 pc -∗ wpStop prog stop tid E2 pc) :=
      Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono h1 (Iris.BI.pure_intro hsub)).trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpMode_mask_mono {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64}
    (hsub : E1 ⊆ E2) :
    wpMode (Extra := Extra) m prog Φ_exit tid E1 pc ⊢ wpMode m prog Φ_exit tid E2 pc := by
  cases m with
  | tot => exact wpModeStop_mask_mono (m := .tot) hsub
  | div => exact wpModeStop_mask_mono (m := .div) hsub

theorem wpStepModeStop_fupd_open {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    iprop(|={E1, E2}=> wpOneStepModeStop m prog stop W tid E2 pc
      (fun tn => iprop(|={E2, E1}=> threadContOf m W tid E1 tn))) ⊢
      wpStepModeStop m prog stop tid E1 pc W :=
  wpOneStepModeStop_fupd_open

theorem wpStepMode_fupd_open {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} :
    iprop(|={E1, E2}=> wpOneStepMode m prog Φ_exit W tid E2 pc
      (fun tn => iprop(|={E2, E1}=> threadContOf m W tid E1 tn))) ⊢
      wpStepMode m prog Φ_exit tid E1 pc W :=
  wpStepModeStop_fupd_open

/-- Open an arbitrary impredicative Iris invariant `inv N I` (`N ⊆ E`) around a single atomic
    step (`wpOneStepModeStop`), exposing `▷ I`. Works in BOTH `.tot` and `.div`. -/
theorem wpOneStepModeStop_inv {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (▷ I -∗ wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)))) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  refine ((Iris.BI.sep_mono (inv_acc N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepModeStop_fupd_open
  have h1 :
      iprop((▷ I ∗ (▷ I -∗ |={E \ N, E}=> emp)) ∗
            (▷ I -∗ wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)))) ⊢
        iprop(wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)) ∗
              (▷ I -∗ |={E \ N, E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  have h2 :
      iprop((▷ I ∗ Post tn) ∗ (▷ I -∗ |={E \ N, E}=> emp)) ⊢
        iprop((|={E \ N, E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

theorem wpOneStepMode_inv {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (▷ I -∗ wpOneStepMode m prog Φ_exit childWp tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)))) ⊢
      wpOneStepMode m prog Φ_exit childWp tid E pc Post :=
  wpOneStepModeStop_inv hsub

/-- Open a timeless Iris invariant `inv N I` (`N ⊆ E`) around `wpOneStepModeStop`, stripping `▷`
    via `inv_acc_timeless`. Works in BOTH `.tot` and `.div`. -/
theorem wpOneStepModeStop_inv_timeless {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Iris.BI.Timeless I] {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  refine ((Iris.BI.sep_mono (inv_acc_timeless N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepModeStop_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N, E}=> emp)) ∗
            (I -∗ wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
        iprop(wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)) ∗
              (I -∗ |={E \ N, E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N, E}=> emp)) ⊢
        iprop((|={E \ N, E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

theorem wpOneStepMode_inv_timeless {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Iris.BI.Timeless I] {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepMode m prog Φ_exit childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepMode m prog Φ_exit childWp tid E pc Post :=
  wpOneStepModeStop_inv_timeless hsub

/-- Open an arbitrary (possibly non-timeless) impredicative Iris invariant `inv N I` (`N ⊆ E`)
    by spending one later credit `£ 1` via `inv_acc_lc`, stripping `▷` before the step. -/
theorem wpOneStepModeStop_inv_lc {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine ((Iris.BI.sep_mono (inv_acc_lc N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepModeStop_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N, E}=> emp)) ∗
            (I -∗ wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
        iprop(wpOneStepModeStop m prog stop childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)) ∗
              (I -∗ |={E \ N, E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N, E}=> emp)) ⊢
        iprop((|={E \ N, E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

theorem wpOneStepMode_inv_lc {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepMode m prog Φ_exit childWp tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepMode m prog Φ_exit childWp tid E pc Post :=
  wpOneStepModeStop_inv_lc hsub

/-- Timeless invariant opening specialized to `wpStepModeStop` (works in BOTH `.tot` and `.div`). -/
theorem wpStepModeStop_inv_timeless {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Iris.BI.Timeless I] {W : WpCarrier Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(I ∗ threadContOf m W tid E tn)))) ⊢
      wpStepModeStop m prog stop tid E pc W :=
  wpOneStepModeStop_inv_timeless hsub

/-- Timeless invariant opening specialized to `wpStepMode` (works in BOTH `.tot` and `.div`). -/
theorem wpStepMode_inv_timeless {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Iris.BI.Timeless I] {W : WpCarrier Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepMode m prog Φ_exit W tid (E \ N) pc
        (fun tn => iprop(I ∗ threadContOf m W tid E tn)))) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_inv_timeless hsub

/-- Non-timeless invariant opening specialized to `wpStepModeStop` via later credit `£ 1`. -/
theorem wpStepModeStop_inv_lc {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {W : WpCarrier Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(I ∗ threadContOf m W tid E tn)))) ⊢
      wpStepModeStop m prog stop tid E pc W :=
  wpOneStepModeStop_inv_lc hsub

/-- Non-timeless invariant opening specialized to `wpStepMode` via later credit `£ 1` (`inv_acc_lc`). -/
theorem wpStepMode_inv_lc {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {W : WpCarrier Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepMode m prog Φ_exit W tid (E \ N) pc
        (fun tn => iprop(I ∗ threadContOf m W tid E tn)))) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_inv_lc hsub

/-- Step-indexed Löb induction for `wpModeStop .div` (`wpStop`). -/
theorem wpModeStop_loeb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIPropFor Extra}
    (h : iprop(▷ (∀ pc, P pc -∗ wpModeStop .div prog stop tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ wpModeStop .div prog stop tid E pc)) :
    ∀ pc, P pc ⊢ wpModeStop .div prog stop tid E pc :=
  wpStop_loeb h

/-- Step-indexed Löb induction for `wpMode .div` (`wpGen`). -/
theorem wpMode_loeb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIPropFor Extra}
    (h : iprop(▷ (∀ pc, P pc -∗ wpMode .div prog Φ_exit tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ wpMode .div prog Φ_exit tid E pc)) :
    ∀ pc, P pc ⊢ wpMode .div prog Φ_exit tid E pc :=
  wpGen_loeb h

/-- Step-indexed Löb induction for outcome-only `wp`. -/
theorem wp_loeb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ : TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIPropFor Extra}
    (h : iprop(▷ (∀ pc, P pc -∗ wp prog Φ tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ wp prog Φ tid E pc)) :
    ∀ pc, P pc ⊢ wp prog Φ tid E pc :=
  wpGen_loeb h

/-! ## 5. Explicit-`tid` Resource Aliases & Core Stepping Rules -/

/-- Explicit-`tid` ownership of thread `tid`'s architectural register bank. -/
def regsOwnAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (rb : MachineRegs) : MtIPropFor Extra :=
  ownMtFrag (atTid tid (fragRegs rb))

/-- Explicit-`tid` ownership of thread `tid`'s `TPIDR_EL0` thread pointer with fraction `dq`. -/
def tpidrOwnAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac) (v : BitVec 64) :
    MtIPropFor Extra :=
  ownMtFrag (atTid tid (fragTpidr dq v))

/-- Pure assertion witnessing that `tid` is the process's initial (main) thread (`mainTid = 1`). -/
def isMainThreadAt {Extra : Nat → Iris.GFunctor} (tid : Tid) : MtIPropFor Extra :=
  iprop(⌜tid = mainTid⌝)

theorem regsOwnAt_eq {Extra : Nat → Iris.GFunctor} (tid : Tid) (rb : MachineRegs) :
    regsOwnAt (Extra := Extra) tid rb = ownMtFrag (atTid tid (fragRegs rb)) := by rfl

theorem tpidrOwnAt_eq {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac) (v : BitVec 64) :
    tpidrOwnAt (Extra := Extra) tid dq v = ownMtFrag (atTid tid (fragTpidr dq v)) := by rfl

theorem isMainThreadAt_eq {Extra : Nat → Iris.GFunctor} (tid : Tid) :
    isMainThreadAt (Extra := Extra) tid = iprop(⌜tid = mainTid⌝) := by rfl

instance instTimelessRegsOwnAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (rb : MachineRegs) :
    Iris.BI.Timeless (regsOwnAt (Extra := Extra) tid rb) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid tid (fragRegs rb)))

instance instTimelessTpidrOwnAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac)
    (v : BitVec 64) : Iris.BI.Timeless (tpidrOwnAt (Extra := Extra) tid dq v) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid tid (fragTpidr dq v)))

instance instTimelessIsMainThreadAt {Extra : Nat → Iris.GFunctor} (tid : Tid) :
    Iris.BI.Timeless (isMainThreadAt (Extra := Extra) tid) :=
  inferInstanceAs (Iris.BI.Timeless (iprop(⌜tid = mainTid⌝) : MtIPropFor Extra))

private theorem mtMachine_discard_tpidr (tid : Tid) (dq : Iris.DFrac) (v : BitVec 64) :
    (◯V (atTid tid (fragTpidr dq v)) : MtMachineUR) ~~>
      (◯V (atTid tid (fragTpidr .discard v)) : MtMachineUR) := by
  refine Iris.View.frag_update (R := MtMachineViewRel) fun a _ bf hvr => ?_
  rcases a with ⟨⟨mode, allowOom, ms⟩⟩
  rcases hvr with ⟨hva, hsig, hrel, hconc_rel, htot_rel, hfpcr, hmov, hhw⟩
  have hlinux_eq : (atTid tid (fragTpidr .discard v) • bf).linux =
      (atTid tid (fragTpidr dq v) • bf).linux := rfl
  have hmon_eq : ∀ t, ((atTid tid (fragTpidr .discard v) • bf).threads t).exclMon =
      ((atTid tid (fragTpidr dq v) • bf).threads t).exclMon := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_exclMon]
    split <;> rfl
  have haddr_eq : ∀ t, ((atTid tid (fragTpidr .discard v) • bf).threads t).exclMonAddr =
      ((atTid tid (fragTpidr dq v) • bf).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_exclMonAddr]
    split <;> rfl
  have hconc_eq : ∀ t, ((atTid tid (fragTpidr .discard v) • bf).threads t).concExclMonAddr =
      ((atTid tid (fragTpidr dq v) • bf).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  refine ⟨hva, hsig, ?_, ?_, ?_, hfpcr, hmov, ?_⟩
  · refine ⟨fun t hne => ?_, hlinux_eq ▸ hrel.2.1, hlinux_eq ▸ hrel.2.2.1,
      hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩
    by_cases ht : t = tid
    · subst ht
      have hne_prev : (atTid t (fragTpidr dq v) • bf).threads t ≠ {} := by
        intro hab
        have htp := congrArg ThreadCpuFrag.tpidr hab
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte,
          ThreadCpuFrag.op_tpidr, toThreadCpu, fragTpidr] at htp
        cases hbt : (bf.threads t).tpidr <;> simp [hbt, ORA.op, optionOp] at htp
      obtain ⟨ts, hts, hcpu⟩ := hrel.1 t hne_prev
      refine ⟨ts, hts, ?_⟩
      refine ⟨by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.1,
              ?_,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.2.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr] using hcpu.2.2.2.2.2.2.2.2.2⟩
      have htp := hcpu.2.1
      simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte,
        ThreadCpuFrag.op_tpidr, toThreadCpu, fragTpidr] at htp ⊢
      exact (dfracAgreeOptRel_op_persist htp).2
    · have heq1 : (atTid tid (fragTpidr .discard v) • bf).threads t = bf.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
        exact UORA.unit_left_id
      have heq2 : (atTid tid (fragTpidr dq v) • bf).threads t = bf.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
        exact UORA.unit_left_id
      rw [heq1] at hne ⊢
      rw [← heq2] at hne
      obtain ⟨ts, hts, hcpu⟩ := hrel.1 t hne
      rw [heq2] at hcpu
      exact ⟨ts, hts, hcpu⟩
  · intro hconc
    obtain ⟨hdisc, hdit_rel, hmon_unk⟩ := hconc_rel hconc
    refine ⟨mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff tid _).mpr rfl)
      (mtTpidrDiscardOnly_mono_right hdisc), ?_, fun t => by rw [hmon_eq t]; exact hmon_unk t⟩
    intro t hne
    have hdit_eq : ((atTid tid (fragTpidr .discard v) • bf).threads t).dit =
        ((atTid tid (fragTpidr dq v) • bf).threads t).dit := by
      by_cases ht : t = tid
      · subst ht
        simp [MtMachineFrag.op_threads, atTid, toThreadCpu, fragTpidr]
      · simp [MtMachineFrag.op_threads, atTid, ht]
    rw [hdit_eq] at hne ⊢
    exact hdit_rel t hne
  · intro htot
    cases mode with
    | conc => exact nomatch htot
    | total =>
      intro t ts hts
      rw [hmon_eq t]
      exact htot_rel htot t ts hts
    | totalMon mons =>
      intro t
      have hprev := htot_rel htot t
      dsimp only [MtModeExclMonRel] at hprev ⊢
      generalize mons.find? (fun p => p.1 == t) = opt at hprev ⊢
      cases opt with
      | none =>
        dsimp only at hprev ⊢
        intro ts hts
        rw [hmon_eq t]
        exact hprev ts hts
      | some p =>
        dsimp only at hprev ⊢
        rw [hmon_eq t]
        exact hprev
  · refine ⟨?_, hhw.2.1, hhw.2.2⟩
    cases mode with
    | conc =>
      refine ⟨fun t => by rw [haddr_eq t]; exact hhw.1.1 t,
        fun t ts hts => by rw [hconc_eq t]; exact hhw.1.2.1 t ts hts,
        fun t => by rw [hconc_eq t]; exact hhw.1.2.2.1 t,
        fun t => by rw [haddr_eq t, hconc_eq t]; exact hhw.1.2.2.2 t⟩
    | total =>
      exact ⟨fun t ts hts => by rw [haddr_eq t]; exact hhw.1.1 t ts hts,
        fun t => by rw [hconc_eq t]; exact hhw.1.2 t⟩
    | totalMon _ =>
      exact ⟨fun t ts hts => by rw [haddr_eq t]; exact hhw.1.1 t ts hts,
        fun t => by rw [hconc_eq t]; exact hhw.1.2 t⟩

theorem tpidrOwnAt_discard {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac)
    (v : BitVec 64) :
    tpidrOwnAt (Extra := Extra) tid dq v ⊢ |==> tpidrOwnAt tid .discard v :=
  ownUCMRA_update 2 MachineGName (mtMachine_discard_tpidr tid dq v)

theorem tpidrOwnAt_discard_pers {Extra : Nat → Iris.GFunctor} (tid : Tid) (v : BitVec 64) :
    tpidrOwnAt (Extra := Extra) tid .discard v ⊢ □ tpidrOwnAt tid .discard v := by
  haveI : CoreId (atTid tid (fragTpidr .discard v)) := by
    refine ⟨congrArg some (MtMachineFrag.ext ?_ rfl)⟩
    funext t
    change ORA.core (if t == tid then toThreadCpu (fragTpidr .discard v) else {}) =
      if t == tid then toThreadCpu (fragTpidr .discard v) else {}
    split
    · exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
    · exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
  haveI : CoreId (◯V (atTid tid (fragTpidr .discard v)) : MtMachineUR) := Iris.View.instCoreIdFrag
  exact ownUCMRA_coreId_pers 2 MachineGName (◯V (atTid tid (fragTpidr .discard v)))

instance instPersistentTpidrOwnAtDiscard {Extra : Nat → Iris.GFunctor} (tid : Tid) (v : BitVec 64) :
    Iris.BI.Persistent (tpidrOwnAt (Extra := Extra) tid .discard v) where
  persistent := (tpidrOwnAt_discard_pers tid v).trans Iris.BI.affinely_elim

/-! ### Discard Rules Inside `wpStepModeStop`, `wpStepMode`, `wpModeStop`, & `wpMode` -/

theorem wpStepModeStop_st_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} {q : Iris.Qp} :
    iprop(singleThread (.own q) ∗ (singleThread .discard -∗ wpStepModeStop m prog stop tid E pc W)) ⊢
      wpStepModeStop m prog stop tid E pc W :=
  ((Iris.BI.sep_mono (singleThread_discard q) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpStepModeStop

theorem wpStepMode_st_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra} {q : Iris.Qp} :
    iprop(singleThread (.own q) ∗ (singleThread .discard -∗ wpStepMode m prog Φ_exit tid E pc W)) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_st_discard

theorem wpStepModeStop_tpidr_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra}
    {dq : Iris.DFrac} {v : BitVec 64} :
    iprop(tpidrOwnAt tid dq v ∗ (tpidrOwnAt tid .discard v -∗ wpStepModeStop m prog stop tid E pc W)) ⊢
      wpStepModeStop m prog stop tid E pc W :=
  ((Iris.BI.sep_mono (tpidrOwnAt_discard tid dq v) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpStepModeStop

theorem wpStepMode_tpidr_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra}
    {dq : Iris.DFrac} {v : BitVec 64} :
    iprop(tpidrOwnAt tid dq v ∗ (tpidrOwnAt tid .discard v -∗ wpStepMode m prog Φ_exit tid E pc W)) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_tpidr_discard

theorem wpStepModeStop_dit_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra}
    {dq : Iris.DFrac} {d : Bool} :
    iprop(ditOwnAt tid dq d ∗ (ditOwnAt tid .discard d -∗ wpStepModeStop m prog stop tid E pc W)) ⊢
      wpStepModeStop m prog stop tid E pc W :=
  ((Iris.BI.sep_mono (ditOwnAt_discard tid dq d) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpStepModeStop

theorem wpStepMode_dit_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {W : WpCarrier Extra}
    {dq : Iris.DFrac} {d : Bool} :
    iprop(ditOwnAt tid dq d ∗ (ditOwnAt tid .discard d -∗ wpStepMode m prog Φ_exit tid E pc W)) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_dit_discard

theorem wpModeStop_st_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {q : Iris.Qp} :
    iprop(singleThread (Extra := Extra) (.own q) ∗
          (singleThread .discard -∗ wpModeStop m prog stop tid E pc)) ⊢
      wpModeStop m prog stop tid E pc :=
  ((Iris.BI.sep_mono (singleThread_discard q) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpModeStop

theorem wpMode_st_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {q : Iris.Qp} :
    iprop(singleThread (Extra := Extra) (.own q) ∗
          (singleThread .discard -∗ wpMode m prog Φ_exit tid E pc)) ⊢
      wpMode m prog Φ_exit tid E pc :=
  ((Iris.BI.sep_mono (singleThread_discard q) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpMode

theorem wpModeStop_tpidr_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {dq : Iris.DFrac} {v : BitVec 64} :
    iprop(tpidrOwnAt (Extra := Extra) tid dq v ∗
          (tpidrOwnAt tid .discard v -∗ wpModeStop m prog stop tid E pc)) ⊢
      wpModeStop m prog stop tid E pc :=
  ((Iris.BI.sep_mono (tpidrOwnAt_discard tid dq v) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpModeStop

theorem wpMode_tpidr_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {dq : Iris.DFrac} {v : BitVec 64} :
    iprop(tpidrOwnAt (Extra := Extra) tid dq v ∗
          (tpidrOwnAt tid .discard v -∗ wpMode m prog Φ_exit tid E pc)) ⊢
      wpMode m prog Φ_exit tid E pc :=
  ((Iris.BI.sep_mono (tpidrOwnAt_discard tid dq v) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpMode

theorem wpModeStop_dit_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {dq : Iris.DFrac} {d : Bool} :
    iprop(ditOwnAt (Extra := Extra) tid dq d ∗
          (ditOwnAt tid .discard d -∗ wpModeStop m prog stop tid E pc)) ⊢
      wpModeStop m prog stop tid E pc :=
  ((Iris.BI.sep_mono (ditOwnAt_discard tid dq d) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpModeStop

theorem wpMode_dit_discard {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {dq : Iris.DFrac} {d : Bool} :
    iprop(ditOwnAt (Extra := Extra) tid dq d ∗
          (ditOwnAt tid .discard d -∗ wpMode m prog Φ_exit tid E pc)) ⊢
      wpMode m prog Φ_exit tid E pc :=
  ((Iris.BI.sep_mono (ditOwnAt_discard tid dq d) .rfl).trans
    (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))))).trans
    bupd_wpMode

/-- Forget a concurrent exact-or-cleared exclusive-monitor reservation `concExclMonAtFrag tid ea sz`
    back to wildcard `atTid tid (fragExclMon none)` inside `wpOneStepModeStop` (by opening
    `MtStateInterpStop`'s `ownMtStateAuth ms`, applying `ownMtStateAuth_forget_concExclMonAt`,
    and re-packing `MtStateInterpStop` unchanged). -/
theorem wpOneStepModeStop_forget_concExclMonAt {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {sz : Nat}
    {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(ownMtFrag (Extra := Extra) (concExclMonAtFrag tid ea sz) ∗
          (ownMtFrag (atTid tid (fragExclMon none)) -∗
            wpOneStepModeStop m prog stop childWp tid E pc Post)) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  let K : MtIPropFor Extra :=
    iprop(ownMtFrag (atTid tid (fragExclMon none)) -∗
      wpOneStepModeStop m prog stop childWp tid E pc Post)
  change iprop(ownMtFrag (Extra := Extra) (concExclMonAtFrag tid ea sz) ∗ K) ⊢
    wpOneStepModeStop m prog stop childWp tid E pc Post
  unfold wpOneStepModeStop
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  have hstep :
      iprop(((ownMtFrag (Extra := Extra) (concExclMonAtFrag tid ea sz) ∗ K) ∗
             MtStateInterpStop prog stop ms tr) ∗
            ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝) ⊢
        |==> iprop(((ownMtFrag (atTid tid (fragExclMon none)) ∗ K) ∗
             MtStateInterpStop prog stop ms tr) ∗
            ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝) := by
    refine (Iris.BI.sep_mono ?_ .rfl).trans Iris.BIUpdate.frame_right
    unfold MtStateInterpStop
    have hpull :
        ∀ (A B C D : MtIPropFor Extra),
          iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((C ∗ A) ∗ (B ∗ D)) := fun _ _ _ _ => by
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
        ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans ?_
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
    have hpush :
        ∀ (A B C D : MtIPropFor Extra),
          iprop((C ∗ A) ∗ (B ∗ D)) ⊢ iprop((A ∗ B) ∗ (C ∗ D)) := fun _ _ _ _ => by
      refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
      exact Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
    exact (hpull _ _ _ _).trans
      ((Iris.BI.sep_mono (ownMtStateAuth_forget_concExclMonAt ms tid ea sz) .rfl).trans
        (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (hpush _ _ _ _))))
  refine (hstep.trans (bupd_fupd (E := E))).trans ((fupd_mono ?_).trans fupd_trans)
  have hwand : iprop(ownMtFrag (Extra := Extra) (atTid tid (fragExclMon none)) ∗ K) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post :=
    Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono hwand .rfl) .rfl).trans ?_
  unfold wpOneStepModeStop
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono ((Iris.BI.forall_elim ms).trans (Iris.BI.forall_elim tr)) .rfl) .rfl).trans ?_
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem wpModeStop_forget_concExclMonAt {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {sz : Nat} :
    iprop(ownMtFrag (Extra := Extra) (concExclMonAtFrag tid ea sz) ∗
          (ownMtFrag (atTid tid (fragExclMon none)) -∗ wpModeStop m prog stop tid E pc)) ⊢
      wpModeStop m prog stop tid E pc := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
    ((Iris.BI.wand_elim .rfl).trans wpModeStop_to_wpStepModeStop))).trans ?_
  exact wpOneStepModeStop_forget_concExclMonAt.trans wpStepModeStop_to_wpModeStop

theorem wpMode_forget_concExclMonAt {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {sz : Nat} :
    iprop(ownMtFrag (Extra := Extra) (concExclMonAtFrag tid ea sz) ∗
          (ownMtFrag (atTid tid (fragExclMon none)) -∗ wpMode m prog Φ_exit tid E pc)) ⊢
      wpMode m prog Φ_exit tid E pc := by
  cases m
  · exact wpModeStop_forget_concExclMonAt (m := .tot) (stop := termStop Φ_exit)
  · exact wpModeStop_forget_concExclMonAt (m := .div) (stop := termStop Φ_exit)

/-! ### Trace-Channel Step Abstraction & Erased Shorthand -/

/-- Persistent erased-trace bundle (`effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCredUnbounded`). -/
def erasedTrace {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCredUnbounded)

theorem erasedTrace_eq {Extra : Nat → Iris.GFunctor} :
    erasedTrace (Extra := Extra) = iprop(effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCredUnbounded) := by rfl

instance instPersistentErasedTrace {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (erasedTrace (Extra := Extra)) := by
  unfold erasedTrace; infer_instance

instance instTimelessErasedTrace {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Timeless (erasedTrace (Extra := Extra)) := by
  unfold erasedTrace; infer_instance

/-- Frame-preserving trace-channel step advancing `ownTraceChanAuth tr rem` by `delta`. -/
def TraceChanStep {Extra : Nat → Iris.GFunctor}
    (delta : List Arm64.Effect) (P Q : MtIPropFor Extra) : Prop :=
  ∀ (tr : List Arm64.Effect) (rem : Nat),
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P) ⊢
      |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') ∗ Q)

theorem traceChanStep_eq {Extra : Nat → Iris.GFunctor}
    (delta : List Arm64.Effect) (P Q : MtIPropFor Extra) :
    TraceChanStep (Extra := Extra) delta P Q =
      (∀ (tr : List Arm64.Effect) (rem : Nat),
        iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P) ⊢
          |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') ∗ Q)) := by rfl

theorem traceChanStep_iff {Extra : Nat → Iris.GFunctor}
    (delta : List Arm64.Effect) (P Q : MtIPropFor Extra) :
    TraceChanStep (Extra := Extra) delta P Q ↔
      ∀ (tr : List Arm64.Effect) (rem : Nat),
        iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P) ⊢
          |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') ∗ Q) := by exact Iff.rfl

theorem traceChanStep_erased {Extra : Nat → Iris.GFunctor} (delta : List Arm64.Effect) :
    TraceChanStep (Extra := Extra) delta erasedTrace erasedTrace := fun tr rem =>
  (traceChan_step_erased tr delta rem).trans
    (Iris.BIUpdate.mono (Iris.BI.sep_mono (Iris.BI.exists_intro_trans rem .rfl) .rfl))

theorem traceChanStep_nil {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) :
    TraceChanStep (Extra := Extra) [] P P := fun tr rem => by
  rw [List.append_nil]
  exact (Iris.BI.sep_mono (Iris.BI.exists_intro_trans rem .rfl) .rfl).trans Iris.BIUpdate.intro

/-! ### Core Stepping Skeleton & Machine-Instruction Helpers -/

/-- Little-endian 32-bit encoding of `SVC #0` (`0xd4000001`). -/
@[expose] def svc0WordU : BitVec 32 := 0xd4000001#32

theorem decode_svc0WordU : Arm64.decode svc0WordU = some (.system false 0#16) := by
  decide

/-- Whether an AArch64 instruction is an exclusive store (`STXR` / `STXP`). -/
@[expose] def isExclStoreInstrU : Instr → Bool
  | .stxr .. => true
  | .stxp .. => true
  | _ => false

/-- Whether an AArch64 instruction is an exclusive load (`LDXR` / `LDXP`). -/
@[expose] def isExclLoadInstrU : Instr → Bool
  | .ldxr .. => true
  | .ldxp .. => true
  | _ => false

/-- Whether an AArch64 instruction has deterministic `execInstCore` (`execInstCore inst s = .det (execInstPure inst s)`). -/
@[expose] def isDetPureInstrU : Instr → Bool
  | .sve (.wrffr _) => false
  | .sysReg false 0x5a20#15 _ => false
  | _ => true

/-- Whether an AArch64 instruction is an SVE `MOVPRFX` prefix. -/
@[expose] def isMovprfxInstrU : Instr → Bool
  | .sve (.movprfxUnpred _ _) => true
  | .sve (.movprfxPred _ _ _ _ _) => true
  | _ => false

private theorem isDetPure_of_isDetPureInstrU {inst : Instr} (h : isDetPureInstrU inst = true) :
    inst.isDetPure = true := by
  cases inst with
  | sve op => cases op <;> first | rfl | exact h
  | sysReg isRead sysreg rt =>
    cases isRead
    · by_cases hsr : sysreg = 0x5a20#15
      · subst hsr; simp [isDetPureInstrU] at h
      · simp [Arm64.Instr.isDetPure, hsr]
    · rfl
  | _ => rfl

private theorem isMovprfx_of_isMovprfxInstrU {inst : Instr} (h : isMovprfxInstrU inst = false) :
    inst.isMovprfx = false := by
  cases inst with
  | sve op => cases op <;> first | rfl | exact h
  | _ => rfl

private theorem exclMonOk_ite {c : Prop} [Decidable c] {s a b : State}
    (ha : a.exclMon = none ∨ a.exclMon = s.exclMon)
    (hb : b.exclMon = none ∨ b.exclMon = s.exclMon) :
    (if c then a else b).exclMon = none ∨ (if c then a else b).exclMon = s.exclMon := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem execLdN_goRegs_exclMon (zt : BitVec 5) (loadOneReg : Nat → Option (BitVec 2048)) :
    ∀ rem r (cur s' : State),
      Sve.execLdN.goRegs zt loadOneReg rem r cur = some s' →
      s'.exclMon = cur.exclMon
  | 0, _, cur, s', h => by simp [Sve.execLdN.goRegs] at h; rw [← h]
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOneReg r with
    | none => rw [hl] at h; cases h
    | some zVal =>
      rw [hl] at h
      dsimp only at h
      exact execLdN_goRegs_exclMon zt loadOneReg k (r + 1)
        (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal) s' h

private theorem execLdN_exclMon (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    (Sve.execLdN nreg es pg zt addr s).exclMon = s.exclMon := by
  unfold Sve.execLdN
  dsimp only
  split
  · rfl
  · rename_i s' h
    exact execLdN_goRegs_exclMon zt _ nreg 0 s s' h

private theorem simdLoadRegsUntag_exclMon (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ k vt _rawEa (_s : State),
      (simdLoadRegsUntag untag sz m k vt _rawEa _s).exclMon = _s.exclMon
  | 0, _, _, _ => rfl
  | k + 1, vt, _rawEa, _s => simdLoadRegsUntag_exclMon untag sz m k (vt + 1#5) _ _

private theorem simdLoadRegs_exclMon (sz : SimdMemSize) (m : Memory) :
    ∀ k vt _ea (_s : State),
      (simdLoadRegs sz m k vt _ea _s).exclMon = _s.exclMon
  | 0, _, _, _ => rfl
  | k + 1, vt, _ea, _s => simdLoadRegs_exclMon sz m k (vt + 1#5) _ _

private theorem exclMonOk_execSveMemOrCtrl? (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') :
    s'.exclMon = none ∨ s'.exclMon = s.exclMon := by
  cases op <;> (
    dsimp only [Sve.execMemOrCtrl?, Sve.execLd1, Sve.execLd1Normal, Sve.execSt1,
      Sve.execLd1rq, Sve.execStN] at h
    repeat (first
      | (cases h; first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | (exact Or.inr (execLdN_exclMon _ _ _ _ _ _))
          | (repeat (first
              | exact Or.inl rfl
              | exact Or.inr rfl
              | (exact Or.inr (execLdN_exclMon _ _ _ _ _ _))
              | split))
          | done)
      | split at h))

private theorem exclMonOk_execSveArith? (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') :
    s'.exclMon = none ∨ s'.exclMon = s.exclMon := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat (first
      | (cases h; first | exact Or.inl rfl | exact Or.inr rfl | done)
      | split at h))

private theorem exclMonOk_execSveFp? (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') :
    s'.exclMon = none ∨ s'.exclMon = s.exclMon := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat (first
      | (cases h; first | exact Or.inl rfl | exact Or.inr rfl | done)
      | split at h))

/-- Every non-`LDXR`/`LDXP` `execInstPure` step either clears `exclMon` to `none` or preserves
    `s.exclMon`. -/
theorem execInstPure_exclMon_none_or_eq (inst : Instr) (s : State)
    (hnld : isExclLoadInstrU inst = false) :
    (execInstPure inst s).exclMon = none ∨ (execInstPure inst s).exclMon = s.exclMon := by
  cases inst <;> first
  | (simp [isExclLoadInstrU] at hnld; done)
  | (unfold execInstPure execSveInst
     split
     · exact Or.inr rfl
     · split
       · exact Or.inr rfl
       · cases h1 : Sve.execMemOrCtrl? _ s with
         | some s' => exact exclMonOk_execSveMemOrCtrl? _ s s' h1
         | none =>
           cases h2 : Sve.execArith? _ s with
           | some s' => exact exclMonOk_execSveArith? _ s s' h2
           | none =>
             cases h3 : Sve.execFp? _ s with
             | some s' => exact exclMonOk_execSveFp? _ s s' h3
             | none => exact Or.inr rfl)
  | (dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry,
       execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execCondSelect,
       execCondCompare, execDataProc1, execDataProc2, execDataProc3, execLdr, execLdrLit,
       execStr, execLdp, execStp, applySimdResult, applySimdSatResult]
     repeat (first
       | exact Or.inl rfl
       | exact Or.inr rfl
       | (exact Or.inr (simdLoadRegsUntag_exclMon _ _ _ _ _ _ _))
       | (exact Or.inr (simdLoadRegs_exclMon _ _ _ _ _ _))
       | with_reducible apply exclMonOk_ite
       | split))

theorem execThreadPure_nonExclU {ms : MtState} {tid : Tid} {ts : ThreadState}
    {inst : Instr} (_hnst : isExclStoreInstrU inst = false) (hnld : isExclLoadInstrU inst = false) :
    ∃ (newMon : Option ExclMonitor) (invOthers : Bool),
      (newMon = none ∨ newMon = ts.exclMon) ∧
      execThreadPure ms tid ts inst =
        ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts)) newMon invOthers := by
  exact ⟨(execInstPure inst (ms.toThreadSingle ts)).exclMon, _,
    execInstPure_exclMon_none_or_eq inst (ms.toThreadSingle ts) hnld, rfl⟩

private theorem exclMonPreserved_applyThreadSingleU {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts)
    (hmon : newMon = none ∨ newMon = ts.exclMon) :
    ExclMonPreservedOrCleared ms (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  intro t ts' hts'
  by_cases ht : t = tid
  · subst ht
    rw [GhostMtState.threads_applyThreadSingle_self] at hts'
    cases hts'
    rcases hmon with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨ts, hts, rfl⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at hts'
    cases invOthers with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hts'
      exact Or.inr ⟨ts', hts', rfl⟩
    | true =>
      simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
      obtain ⟨ts0, hts0, rfl⟩ := hts'
      unfold ThreadState.invalidateExclMonIfChanged
      cases h0 : ts0.exclMon with
      | none => exact Or.inl (by simp)
      | some m =>
        cases hchg : ThreadState.memChangedOnRange ms.shared.mem s'.mem m.addr m.size
        · exact Or.inr ⟨ts0, hts0, by simp [h0, hchg]⟩
        · exact Or.inl (by simp [hchg])

private theorem sep_re_in_emU {Extra : Nat → Iris.GFunctor}
    (F P K A S T B E' : MtIPropFor Extra) :
    iprop((F ∗ P ∗ K) ∗ (A ∗ S ∗ T ∗ B ∗ E')) ⊢ iprop((A ∗ F) ∗ (T ∗ P) ∗ E' ∗ S ∗ B ∗ K) := by
  refine (sep_pull2U.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp ?_)).trans .rfl
  refine (Iris.BI.sep_mono .rfl sep_swU).trans ?_
  refine (sep_pull2U.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp ?_)).trans .rfl
  exact (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans
    (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))).trans
    ((Iris.BI.sep_mono .rfl sep_swU).trans sep_swU)

private theorem sep_re_out_emU {Extra : Nat → Iris.GFunctor}
    (A F T Q E' S B K : MtIPropFor Extra) :
    iprop((A ∗ F) ∗ (T ∗ Q) ∗ E' ∗ S ∗ B ∗ K) ⊢ iprop((A ∗ S ∗ T ∗ B ∗ E') ∗ (F ∗ Q ∗ K)) := by
  have h1 : iprop(E' ∗ S ∗ B ∗ K) ⊢ iprop((S ∗ B ∗ E') ∗ K) :=
    (sep_swU.trans (Iris.BI.sep_mono .rfl sep_swU)).trans
      ((Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr)
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h1)).trans ?_
  refine (Iris.BI.sep_mono .rfl (sep_pull2U.trans (Iris.BI.sep_mono sep_swU .rfl))).trans ?_
  exact sep_pull2U

theorem fetchMem_of_mtRelU {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {rest : MtMachineFrag}
    (hts : ms.threads tid = some ts) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • rest)) :
    prog.fetchMem ms.shared.mem pc = some inst := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_op, projectTid_atTid] at hs
  have ⟨hcan, hread⟩ := canExec_and_read32_of_fragCodeAt_word_core arm64LinuxCpuView hs
  change ms.shared.mem.canExec pc 4 = true at hcan
  change ms.shared.mem.read32 pc = word at hread
  unfold CpuProgram.fetchMem
  have hne : ¬ (pc.toNat % 4 ≠ 0) := fun h => h halign
  simp [hne, hcan, hread, hdec]

private theorem fetchState_of_mtRelU {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {rest : MtMachineFrag}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • rest)) :
    prog.fetchState (ms.toThreadSingle ts) = some inst := by
  have hfmem := fetchMem_of_mtRelU (prog := prog) hts halign hdec hrel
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

private theorem mtMachineRelProp_mono_rightU {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelProp ms (a • b)) : MtMachineRelProp ms b :=
  mtMachineRelProp_mono_left (ORA.comm (x := b) (y := a) ▸ h)

theorem wpOneStepModeStopMem_intro_running {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pmem : Memory → Prop} {Pre : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect),
      MtStateWfU ms →
      Pmem ms.shared.mem →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗
              ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗
                laterMode m iprop(|==> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  Post (threadNextU ms' tid) ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then threadContU m childWp ms' ms.nextTid ⊤
                   else iprop(emp)))))) :
    Pre ⊢ wpOneStepModeStopMem m prog stop childWp tid E pc Pmem Post := by
  unfold wpOneStepModeStopMem
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hpullPm : ∀ A B C D : MtIPropFor Extra,
      iprop(((A ∗ B) ∗ C) ∗ D) ⊢ iprop(C ∗ ((A ∗ B) ∗ D)) := fun A B C D => by
    calc iprop(((A ∗ B) ∗ C) ∗ D)
        ⊢ iprop((C ∗ (A ∗ B)) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
      _ ⊢ iprop(C ∗ ((A ∗ B) ∗ D)) := Iris.BI.sep_assoc.mp
  refine (hpullPm _ _ _ _).trans (mtU_sep_pure_elim_l fun hPm => ?_)
  let BPool : MtIPropFor Extra :=
    iprop((if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else iprop(emp)) ∗
          (if ms.shared.groupExit.isNone then ownExclMonAuth ms else iprop(emp)))
  have hunpack :
      iprop((Pre ∗ MtStateInterpStop prog stop ms tr) ∗
            ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝) ⊢
        iprop(⌜MtStateWfU ms⌝ ∗
              ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝ ∗
              (Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ BPool)) := by
    unfold MtStateInterpStop
    have hpull : ∀ A B C D E' F : MtIPropFor Extra,
        iprop(A ∗ B ∗ C ∗ D ∗ E' ∗ F) ⊢ iprop(D ∗ (A ∗ B ∗ C ∗ F)) := fun _ _ _ _ _ _ => by
      calc iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _)
          ⊢ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right)))
        _ ⊢ iprop(_ ∗ _ ∗ (_ ∗ _) ∗ _) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)
        _ ⊢ iprop(_ ∗ _ ∗ (_ ∗ _) ∗ _) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))
        _ ⊢ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
        _ ⊢ iprop(_ ∗ (_ ∗ _) ∗ _ ∗ _) :=
              Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
        _ ⊢ iprop(_ ∗ (_ ∗ _) ∗ _ ∗ _) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
        _ ⊢ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _) :=
              Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
        _ ⊢ iprop((_ ∗ _) ∗ _ ∗ _ ∗ _) := Iris.BI.sep_assoc.mpr
        _ ⊢ iprop((_ ∗ _) ∗ _ ∗ _ ∗ _) := Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl
        _ ⊢ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _) := Iris.BI.sep_assoc.mp
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (hpull _ _ _ _ _ _)) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
  refine hunpack.trans (mtU_sep_pure_elim_l fun hwf => mtU_sep_pure_elim_l fun hpc => ?_)
  cases hge : ms.shared.groupExit with
  | some st =>
    refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
    refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
    refine mtU_sep_pure_intro_l (Or.inl (by simp [hge])) ?_
    refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
    apply Iris.BI.wand_intro
    exact Iris.BI.sep_comm.mp.trans
      (mtU_sep_pure_elim_l fun ⟨_, hmt⟩ => False.elim (mtStep_not_of_groupExitU hge hmt))
  | none =>
    have hbpool : BPool = iprop(blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) := by
      simp [BPool, hge]
    rw [hbpool]
    cases hts : ms.threads tid with
    | none =>
      refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
      refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
      refine mtU_sep_pure_intro_l (Or.inr (Or.inl (by simp [hts]))) ?_
      refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
      apply Iris.BI.wand_intro
      exact Iris.BI.sep_comm.mp.trans
        (mtU_sep_pure_elim_l fun ⟨hlive, _⟩ => by rw [liveOsTid_none_of_threads_none hts] at hlive; cases hlive)
    | some ts =>
      by_cases hrun : ts.status = .Running
      · obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff ms tid ts).mp hts
        have hlive : liveOsTid ms tid = some os := liveOsTid_of_lthreads hl hrun
        have ⟨hpc_eq, hawake⟩ := hpc ts hts hrun
        refine (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
          (fupd_mask_subseteq (E1 := E) (E2 := ∅) (coPset_empty_subsetU E)) .rfl)).trans ?_
        refine fupd_frame_r.trans (fupd_mono ?_)
        refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
        refine (Iris.BI.sep_mono .rfl (hstep ms os ts tr hwf hPm hge hl hrun hpc_eq hawake)).trans ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans (mtU_sep_pure_elim_l fun ⟨ms'_ex, hprog⟩ => ?_)
        refine mtU_sep_pure_intro_l (Or.inr (Or.inr ⟨os, ms'_ex, hlive, hprog⟩)) ?_
        refine Iris.BI.forall_intro fun os' => Iris.BI.forall_intro fun ms'_raw => ?_
        apply Iris.BI.wand_intro
        refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun ⟨hlive', hmt⟩ => ?_)
        have hos_eq : os' = os := by rw [hlive] at hlive'; exact (Option.some.inj hlive').symm
        subst hos_eq
        refine (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim ms'_raw)).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_emp.mpr.trans
          ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hmt)).trans (Iris.BI.wand_elim .rfl)))).trans ?_
        refine (Iris.BI.sep_mono laterMode_intro .rfl).trans (laterMode_sep.trans (laterMode_mono ?_))
        apply Iris.BI.wand_intro
        refine Iris.BI.sep_elim_left.trans ?_
        refine (Iris.BI.sep_mono .rfl (bupd_fupd (E := ∅))).trans ?_
        refine fupd_frame_l.trans ((fupd_mono ?_).trans fupd_trans)
        exact fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp)
      · have hrun_f : ts.isRunnable = false := by
          unfold ThreadState.isRunnable
          cases hst : ts.status with
          | Running => exact absurd hst hrun
          | _ => rfl
        refine (Iris.BI.affine.trans ?_).trans fupd_empty_mask_introU
        refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
        refine mtU_sep_pure_intro_l (Or.inr (Or.inl (by simp [hts, hrun_f]))) ?_
        refine Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms'_raw => ?_
        apply Iris.BI.wand_intro
        exact Iris.BI.sep_comm.mp.trans
          (mtU_sep_pure_elim_l fun ⟨hlive, _⟩ => by
            rw [liveOsTid_none_of_not_running hts hrun] at hlive; cases hlive)

theorem wpOneStepModeStop_intro_running {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pre : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect),
      MtStateWfU ms →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗
              ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗
                laterMode m iprop(|==> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  Post (threadNextU ms' tid) ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then threadContU m childWp ms' ms.nextTid ⊤
                   else iprop(emp)))))) :
    Pre ⊢ wpOneStepModeStop m prog stop childWp tid E pc Post :=
  (wpOneStepModeStopMem_intro_running (Pmem := fun _ => True)
    fun ms os ts tr hwf _ => hstep ms os ts tr hwf).trans wpOneStepModeStopMem_true_to_base

theorem wpOneStepModeStop_tot_intro_running {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pre : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect),
      MtStateWfU ms →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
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
    Pre ⊢ wpOneStepModeStop .tot prog stop childWp tid E pc Post :=
  wpOneStepModeStop_intro_running (m := .tot) hstep

theorem wpOneStepModeStop_div_intro_running {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pre : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hstep : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect),
      MtStateWfU ms →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗
              ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗
                ▷ |==> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  Post (threadNextU ms' tid) ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then threadContU .div childWp ms' ms.nextTid ⊤
                   else iprop(emp))))) :
    Pre ⊢ wpOneStepModeStop .div prog stop childWp tid E pc Post :=
  wpOneStepModeStop_intro_running (m := .div) hstep

/-! ### 5.1 General Pure Non-`SVC`, Non-`STXR`/`STXP` Instruction Stepping Rule -/

/-- General stepping rule for any single non-`SVC #0`, non-`STXR`/`STXP` instruction at `pc`
    over an arbitrary stopping predicate `stop`, where `execInstPure` succeeds cleanly
    (`status = .Running`, `pc = pc'`), updating arbitrary machine fragments `f → f'` and
    orthogonal trace channels `P_tc → Q_tc`. Proved once on `.tot` and valid for BOTH `twpStop`
    and `wpStop`. -/
theorem wpStepModeStop_pure_gen {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr}
    {f f' : MtMachineFrag} {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstrU inst = false)
    (hstep_ok : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts →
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
      (∀ os, ms.osTid tid = some os →
        TraceChanStep (Extra := Extra)
          (mtStepEffects prog ms.ms os (execThreadPure ms.ms os ts inst)) P_tc Q_tc))
    (hmon_unk : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f' := by
      intro h t
      have ht := h t
      simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon,
        fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
        fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
        apply_ite ThreadCpuFrag.exclMon] at ht ⊢
      exact ht)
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
          (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ⊢
      wpStepModeStop m prog stop tid E pc W := by
  refine Iris.BI.Entails.trans ?_ wpStepModeStop_tot_to_mode
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos : ms.osTid tid = some os := GhostMtState.osTid_of_lthreads hl
  have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag f ∗ P_tc ∗ (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
         MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) ∧
         MtDitRel ms (atTid tid (fragCodeAt pc (leBytes32 word)) • f) ∧
         MtMovprfxInv ms ∧
         prog.fetchState (ms.toThreadSingle ts) = some inst⌝ := by
    have hdrop :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               ownMtFrag f ∗ P_tc ∗ (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word)) • f)) := by
      rw [ownMtFrag_op]
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left)
        Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
    refine hdrop.trans ?_
    refine (Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
      (Iris.BI.and_intro (ownMtStateAuth_frag_ditRel ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))).trans ?_
    refine Iris.BI.pure_elim_left fun ⟨hva, hsig, hrel⟩ =>
      Iris.BI.pure_elim_left fun hdit => Iris.BI.pure_elim' fun hmov => Iris.BI.pure_intro
        ⟨hva, hsig, hrel, hdit, hmov, fetchState_of_mtRelU hts hpc halign hdec hrel⟩
  refine (assert_pure_mtU hagree).trans
    (mtU_sep_pure_elim_l fun ⟨hva, hsig, hrel, hdit, hmov_inv, hfetch⟩ => ?_)
  have hinfo := hstep_ok ms ts hts hrun hpc hawake hva hsig hrel hdit
  rcases hinfo with ⟨hs'_run, hs'_pc, hs'_mem, hva', hos', hf_upd, hdisc, hdit_upd, htc_all⟩
  have htc := htc_all os hos
  obtain ⟨newMon, invOthers, hnewMon, hexec_eq⟩ := execThreadPure_nonExclU (ms := ms.ms) (tid := os) (ts := ts) hnot_stxr hnot_ldxr
  let s' := execInstPure inst (ms.toThreadSingle ts)
  let ms1 := ms.applyThreadSingle tid ts s' newMon invOthers
  have hmov_ts : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmov_inv tid ts hts
  have hexec_det : execInst inst (ms.toThreadSingle ts) = .det s' :=
    execInst_eq_det hmov_ts (isDetPure_of_isDetPureInstrU hdet)
  have hms1_ms : ms1.ms = execThreadPure ms.ms os ts inst := by
    change ms.ms.applyThreadSingle ((ms.osTid tid).getD tid) ts s' newMon invOthers =
      execThreadPure ms.ms os ts inst
    rw [hos, Option.getD_some, hexec_eq]
  have hstep1 : MtStep prog ms.ms os (execThreadPure ms.ms os ts inst) :=
    MtStep.exec hge hts_ms hrun hawake hfetch hnot_svc (by rw [hexec_det]; rfl)
  refine mtU_sep_pure_intro_l ⟨execThreadPure ms.ms os ts inst, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  have hms'_eq : ms'_raw = ms1.ms := by
    rw [hms1_ms]
    cases hmt with
    | exec _ hts' _ _ hfet _ hrel =>
      rw [hts_ms] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      rw [hexec_det] at hrel
      change _ = s' at hrel
      rw [hrel]; rfl
    | exec_svc _ hts' _ _ hfet _ _ =>
      rw [hts_ms] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnot_svc
    | exec_svc_movprfx _ hts' _ _ hfet _ =>
      rw [hts_ms] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnot_svc
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_ms] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | deliver_sig _ _ hts' _ _ _ hsig' _ =>
      rw [hts_ms] at hts'; cases hts'
      rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdepth _ _ =>
      rw [hts_ms] at hts'; cases hts'
      have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_spurious_wake _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
  subst hms'_eq
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨?_, fun t ts0 ht0 => ?_⟩
    · change s'.os.rlimits = {}
      rw [hos']
      exact hsig.1
    · by_cases ht : t = tid
      · subst ht
        rw [GhostMtState.threads_applyThreadSingle_self] at ht0
        cases ht0
        change s'.os.sigPending &&& ~~~s'.os.sigMask = 0#64 ∧
          s'.os.sigPending &&& ~~~SIGABRT_MASK = 0#64
        rw [hos']
        exact hsig.2 t ts hts
      · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at ht0
        cases invOthers with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ht0
          exact hsig.2 t ts0 ht0
        | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at ht0
          rcases ht0 with ⟨ts_prev, hprev, rfl⟩
          exact hsig.2 t ts_prev hprev
  have hzva1 : ms1.shared.zvaGranule = ms.shared.zvaGranule :=
    execInstPure_zvaGranule inst (ms.toThreadSingle ts)
  have hcl1 : ms1.shared.cacheLine = ms.shared.cacheLine :=
    execInstPure_cacheLine inst (ms.toThreadSingle ts)
  have hupd_m := ownMtStateAuth_frag_update (Extra := Extra) (ms := ms) (ms' := ms1) (f := f) (f' := f')
    hva' hsig1 (hf_upd newMon invOthers) hdisc (hdit_upd newMon invOthers) hmon_unk
    (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr (execInstPure_fpcr_eq inst h_not_msr_fpcr))
    (hmov' := fun hmov => mtMovprfxInv_applyThreadSingle hts hmov
      (execInstPure_pendingMovprfx_none inst (hmov tid ts hts) (isMovprfx_of_isMovprfxInstrU hnm)))
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap hhw_upd.1 hhw_upd.2.1 hhw_upd.2.2.1 hhw_upd.2.2.2
        hzva1 hcl1 (exclMonPreservedOrCleared_applyThreadSingle hts hnewMon) hhw
        (hcpuf := hcpuf) (hcpu := execInstPure_cpu inst (ms.toThreadSingle ts)))
  have hupd_tc :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
        |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms1.ms) rem') ∗ Q_tc) :=
    sep_exists_elim_lU fun rem => by
      rw [hms1_ms]
      exact htc tr rem
  have hupd_em : ownExclMonAuth (Extra := Extra) ms ⊢ |==> ownExclMonAuth ms1 :=
    exclMon_step_ro hs'_mem (Nat.le_refl _) (exclMonPreserved_applyThreadSingleU hts hnewMon)
  have hre_in :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag f ∗ P_tc ∗ (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop((ownMtStateAuth ms ∗ ownMtFrag f) ∗
              ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
              ownExclMonAuth ms ∗
              ownSpawnAuth (mtIsMultiThreaded ms) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗
              (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
    exact sep_re_in_emU _ _ _ _ _ _ _ _
  refine hre_in.trans ?_
  refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono hupd_tc (Iris.BI.sep_mono hupd_em .rfl))).trans ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right)).trans ?_
  refine ((Iris.BI.sep_mono .rfl bupd_sepU).trans bupd_sepU).trans (Iris.BIUpdate.mono ?_)
  have hwf1 : MtStateWfU ms1 :=
    mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inl hs'_run) (fun _ _ _ => trivial) (fun _ _ => hs'_run)
  have hge1 : ms1.shared.groupExit = none := by
    change (match s'.status with | .Running => ms.shared.groupExit | st => some st) = none
    rw [hs'_run, hge]
  have hmt1 : mtIsMultiThreaded ms1 = mtIsMultiThreaded ms := rfl
  have hpool1 : blockedRegsPoolU (Extra := Extra) ms1 (ms1.nextTid - 1) =
      blockedRegsPoolU ms (ms.nextTid - 1) :=
    blockedRegsPoolU_applyThreadSingle hts hawake
  have htn1 : threadNextU ms1 tid = .runnable pc' := by
    rw [threadNextU_eq, hge1]
    dsimp only [ms1]
    rw [GhostMtState.threads_applyThreadSingle_self]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    change (if s'.status == .Running then ThreadNextU.runnable s'.pc else .done) = .runnable pc'
    rw [hs'_run, hs'_pc]; rfl
  have hchild1 : (if ms1.nextTid > ms.nextTid then threadContU .tot W ms1 ms.nextTid ⊤ else iprop(emp)) =
      iprop(emp) := by
    have hnot : ¬ (ms1.nextTid > ms.nextTid) := Nat.lt_irrefl _
    simp [hnot]
  refine Iris.BI.exists_intro_trans ms1 ?_
  refine mtU_sep_pure_intro_l ⟨rfl, ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers⟩ ?_
  rw [htn1, hchild1]
  have hsi1 :
      iprop(ownMtStateAuth (Extra := Extra) ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms1.ms) rem') ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ⊢
        MtStateInterpStop prog stop ms1 (tr ++ mtStepEffects prog ms.ms os ms1.ms) := by
    rw [← hmt1, ← hpool1]
    have hb1 : (if ms1.shared.groupExit.isNone then blockedRegsPoolU (Extra := Extra) ms1 (ms1.nextTid - 1)
        else iprop(emp)) = blockedRegsPoolU ms1 (ms1.nextTid - 1) := by simp [hge1]
    have hem1 : (if ms1.shared.groupExit.isNone then ownExclMonAuth (Extra := Extra) ms1
        else iprop(emp)) = ownExclMonAuth ms1 := by simp [hge1]
    rw [← hb1, ← hem1]
    exact mtStateInterpStop_intro hwf1 (Or.inl (by simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hge1]))
  have hcont1 :
      iprop(ownMtFrag f' ∗ Q_tc ∗ (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ⊢ W tid E pc' := by
    refine sep_swU.trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
  have hre_out :
      iprop((ownMtStateAuth (Extra := Extra) ms1 ∗ ownMtFrag f') ∗
            ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms1.ms) rem') ∗ Q_tc) ∗
            ownExclMonAuth ms1 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗
            (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ⊢
        iprop((ownMtStateAuth ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms1.ms) rem') ∗
               blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
              (ownMtFrag f' ∗ Q_tc ∗ (ownMtFrag f' -∗ Q_tc -∗ W tid E pc'))) := by
    exact sep_re_out_emU _ _ _ _ _ _ _ _
  refine hre_out.trans (Iris.BI.sep_mono hsi1 ?_)
  refine hcont1.trans ?_
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono wokenRegsPoolU_applyThreadSingle .rfl)

/-- General stepping rule for any single non-`SVC #0`, non-`STXR`/`STXP` instruction at `pc`
    specialized to `termStop Φ_exit`. Proved once on `.tot` and valid for BOTH `twp` and `wp`. -/
theorem wpStepMode_pure_gen {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr}
    {f f' : MtMachineFrag} {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstrU inst = false)
    (hstep_ok : ∀ (ms : GhostMtState) (ts : ThreadState),
      ms.threads tid = some ts →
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
      (∀ os, ms.osTid tid = some os →
        TraceChanStep (Extra := Extra)
          (mtStepEffects prog ms.ms os (execThreadPure ms.ms os ts inst)) P_tc Q_tc))
    (hmon_unk : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f' := by
      intro h t
      have ht := h t
      simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon,
        fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
        fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag,
        apply_ite ThreadCpuFrag.exclMon] at ht ⊢
      exact ht)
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
          (ownMtFrag f' -∗ Q_tc -∗ W tid E pc')) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_pure_gen halign hdec hnot_svc hnot_stxr hstep_ok hmon_unk hnot_ldxr h_not_msr_fpcr hdet hnm hhw_upd (hcpuf := hcpuf)

/-! ### 5.2 `SYS_exit_group` Stepping Rule (`wpStepMode_exit_group_gen`) -/

private theorem mtMachineRelProp_setThread_groupExitU {ms ms' : GhostMtState} {tid : Tid}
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
    (hstk : ms'.shared.isStackByte = ms.shared.isStackByte := by rfl) :
    ∀ f_frame : MtMachineFrag, MtMachineRelProp ms f_frame → MtMachineRelProp ms' f_frame := by
  intro f ⟨hT, hSh, hL, hIc, hzva, hcl⟩
  refine ⟨fun t hne => ?_, hSh, ?_, ?_, hzva, hcl⟩
  · obtain ⟨ts0, hts0, hcpu⟩ := hT t hne
    rw [hth t]
    by_cases ht : t = tid
    · subst ht
      rw [hts] at hts0; cases hts0
      refine ⟨ts', by simp, ?_⟩
      simpa [ThreadCpuRel, hregs, htp, hef, hsas, hsm, hsp] using hcpu
    · exact ⟨ts0, by simp [ht, hts0], hcpu⟩
  · rw [hmem]
    exact (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms'.toLinuxOsState)
      hbrkS.symm hbrk.symm hfs.symm htr.symm hsa.symm hpm.symm hSh hstk.symm).mp hL
  · exact ⟨fun a ag h => hic ▸ hIc.1 a ag h, fun a r h => hmem ▸ hic ▸ hIc.2 a r h⟩

/-- `SYS_exit_group` (`94`) stepping rule on any thread `tid` at arbitrary mask `E`, terminating
    directly into `Φ_exit ms' (.exited out) tr'`. Proved once on `.tot` and valid for BOTH `twp`
    and `wp`. -/
theorem wpStepMode_exit_group_gen {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {P_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT_GROUP)
    (hTc : ∀ (os : Tid) (ms ms' : MtState) (ts : ThreadState) (tr : List Arm64.Effect) (rem : Nat),
      ms.threads os = some ts →
      MtExitGroupStep ms os ts ms' →
      ms'.shared.fs.entries = entries →
      let out : ProcessOutcome := {
        exitCode := rb.x0 &&& 0xff#64, signal := none,
        stdout := outBytes, stderr := errBytes, fs := ms'.shared.fs }
      iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
        |==> iprop(⌜Φ_exit ms' (.exited out) (tr ++ mtStepEffects prog ms os ms')⌝ ∗
                   ∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms os ms') rem')) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          ownMtFrag (atTid tid (fragStdout outBytes)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes)) ∗
          ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
          P_tc) ⊢
      wpStepMode m prog Φ_exit tid E pc W := by
  refine Iris.BI.Entails.trans ?_ wpStepMode_tot_to_mode
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos : ms.osTid tid = some os := GhostMtState.osTid_of_lthreads hl
  have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
             regsOwnAt tid rb ∗
             ownMtFrag (atTid tid (fragStdout outBytes)) ∗
             ownMtFrag (atTid tid (fragStderr errBytes)) ∗
             ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
             P_tc) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         prog.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb ∧
         ProcessOutcome.traceStreamBytes .stdout ms.shared.trace = outBytes ∧
         ProcessOutcome.traceStreamBytes .stderr ms.shared.trace = errBytes ∧
         ms.shared.fs.entries = entries⌝ := by
    have hdrop :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               ownMtFrag (atTid tid (fragStdout outBytes)) ∗
               ownMtFrag (atTid tid (fragStderr errBytes)) ∗
               ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
               P_tc) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          iprop(ownMtStateAuth ms ∗
                ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU)) •
                  (atTid tid (fragRegs rb) •
                   (atTid tid (fragStdout outBytes) •
                    (atTid tid (fragStderr errBytes) •
                     atTid tid (fragFsEntries dq entries)))))) := by
      unfold regsOwnAt
      rw [ownMtFrag_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))))
        Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
    refine (hdrop.trans (Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
      (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))).trans ?_
    refine Iris.BI.pure_elim_left fun ⟨hva, hsig, hrel⟩ => Iris.BI.pure_elim' fun hmov_inv => ?_
    have hfetch := fetchState_of_mtRelU (prog := prog) hts hpc halign decode_svc0WordU hrel
    have hrest1 := mtMachineRelProp_mono_rightU hrel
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
    exact Iris.BI.pure_intro ⟨hva, hsig, hmov_inv, hfetch, hrb, hout, herr, hfs_rel⟩
  refine (assert_pure_mtU hagree).trans
    (mtU_sep_pure_elim_l fun ⟨hva, hsig, hmov_inv, hfetch, hrb, hout, herr, hent⟩ => ?_)
  have hmov_ts : ts.sve.pendingMovprfx = none := hmov_inv tid ts hts
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_EXIT_GROUP := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  let code : BitVec 64 := rb.x0 &&& 0xff#64
  let mkTs (sve' : SveState) : ThreadState :=
    { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
  let mkMsRaw (sve' : SveState) : MtState := {
    ms.ms with
    shared := { ms.shared with groupExit := some (.Exited code) }
    threads := fun t => if t == os then some (mkTs sve') else ms.ms.threads t }
  let mkMs (sve' : SveState) : GhostMtState :=
    ms.exitThread tid (mkTs sve') ms.shared.mem false (some (.Exited code))
  have hmkMs_ms : ∀ sve', (mkMs sve').ms = mkMsRaw sve' := fun sve' => by
    unfold mkMs mkMsRaw GhostMtState.exitThread
    simp [hos]
  have hmkMs_threads : ∀ sve' t, (mkMs sve').threads t = if t == tid then some (mkTs sve') else ms.threads t := by
    intro sve' t
    unfold mkMs GhostMtState.threads GhostMtState.exitThread
    by_cases h : (t == tid) = true
    · simp [h]
    · simp [h]
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = mkMsRaw sve' := fun ms'_raw => by
    unfold MtSvcStep MtExitGroupStep
    have h1 : (SYS_EXIT_GROUP == SYS_CLONE) = false := by decide
    have h2 : (SYS_EXIT_GROUP == SYS_EXIT) = false := by decide
    simp only [hthreads, hx8, hx0, h1, h2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have hstep1 : MtStep prog ms.ms os (mkMsRaw ts.sve) :=
    MtStep.exec_svc hge hts_ms hrun hawake hfetch hmov_ts ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov_ts, rfl⟩)
  refine mtU_sep_pure_intro_l ⟨mkMsRaw ts.sve, hstep1⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      ms'_raw = mkMsRaw sve' := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc _ =>
      rw [hts_ms] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
      exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_ms] at hts'; cases hts'
      exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_ms] at hts'; cases hts'
      rw [hmov_ts] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_ms] at hts'; cases hts'
      rw [hfetch] at hfet; cases hfet
    | deliver_sig _ _ hts' _ _ _ hsig' _ =>
      rw [hts_ms] at hts'; cases hts'
      rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdepth _ _ =>
      rw [hts_ms] at hts'; cases hts'
      have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_spurious_wake _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
  rcases hex with ⟨sve', hsve', hsve_mp', rfl⟩
  let ts' := mkTs sve'
  let ms1 := mkMs sve'
  have hsig1 : MtSigStateInv ms1 := by
    refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
    rw [hmkMs_threads sve' t] at ht0
    by_cases h : (t == tid) = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hsig.2 tid ts hts
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hsig.2 t ts0 ht0
  have hdit1 : ∀ f_frame : MtMachineFrag, MtDitRel ms f_frame → MtDitRel ms1 (({} : MtMachineFrag) • f_frame) := by
    intro ff hdit t hne
    have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
    rw [hunit, UORA.unit_left_id] at hne ⊢
    obtain ⟨ts0, hts0, hd⟩ := hdit t hne
    by_cases ht : t = tid
    · subst ht
      rw [hts] at hts0; cases hts0
      exact ⟨ts', by rw [hmkMs_threads sve' t]; simp [ts'], by simpa [ts', mkTs] using hd⟩
    · exact ⟨ts0, by rw [hmkMs_threads sve' t]; simp [ht, hts0], hd⟩
  have hupd_m := ownMtStateAuth_update_alloc (Extra := Extra) (ms := ms) (ms' := ms1) (f' := {})
    hva hsig1 (fun f_frame _ _ hrel => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      exact mtMachineRelProp_setThread_groupExitU (ms' := ms1) (ts' := ts')
        hts rfl rfl rfl rfl rfl rfl rfl rfl (hmkMs_threads sve') rfl rfl rfl rfl rfl rfl rfl f_frame hrel)
    mtTpidrDiscardOnly_unit hdit1
    (hfpcr' := fun hfpcr t ts0 ht0 => by
      rw [hmkMs_threads sve' t] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hfpcr tid ts hts
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hfpcr t ts0 ht0)
    (hmov' := fun hmov t ts0 ht0 => by
      rw [hmkMs_threads sve' t] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hsve_mp'
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hmov t ts0 ht0)
    (hhw' := fun ff _ hhw => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      refine mtHwMonRel_conc_of_shared_eq (ms := ms) (ms' := ms1) rfl rfl (fun t ts0 ht0 => ?_) hhw
      rw [hmkMs_threads sve' t] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0
        have heq : t = tid := beq_iff_eq.mp h
        subst heq; subst ht0; exact Or.inl rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact Or.inr ⟨ts0, ht0, rfl⟩)
  have hexit_step : MtExitGroupStep ms.ms os ts (mkMsRaw sve') := by
    unfold MtExitGroupStep
    exact ⟨sve', hsve', hsve_mp', by simp [mkMsRaw, mkTs, hx0, code]⟩
  let out1 : ProcessOutcome :=
    { exitCode := code, signal := none, stdout := outBytes,
      stderr := errBytes, fs := (mkMsRaw sve').shared.fs }
  have hupd_tc :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
        |==> iprop(⌜Φ_exit (mkMsRaw sve') (.exited out1)
                     (tr ++ mtStepEffects prog ms.ms os (mkMsRaw sve'))⌝ ∗
                   ∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (mkMsRaw sve')) rem') :=
    sep_exists_elim_lU fun rem => hTc os ms.ms (mkMsRaw sve') ts tr rem hts_ms hexit_step hent
  have hre :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
             regsOwnAt tid rb ∗
             ownMtFrag (atTid tid (fragStdout outBytes)) ∗
             ownMtFrag (atTid tid (fragStderr errBytes)) ∗
             ownMtFrag (atTid tid (fragFsEntries dq entries)) ∗
             P_tc) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop(ownMtStateAuth ms ∗
              ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
              ownSpawnAuth (mtIsMultiThreaded ms)) := by
    refine (Iris.BI.sep_mono
      (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right))))
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))).trans ?_
    calc iprop(P_tc ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem))
        ⊢ iprop(ownMtStateAuth ms ∗ P_tc ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem)) :=
          Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
      _ ⊢ iprop(ownMtStateAuth ms ∗
                ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
                ownSpawnAuth (mtIsMultiThreaded ms)) := by
          refine Iris.BI.sep_mono .rfl ?_
          refine (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans ?_
          exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
  refine hre.trans ?_
  refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono hupd_tc .rfl)).trans ?_
  refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_) |>.trans Iris.BIUpdate.trans
  refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans bupd_frame_lU
  |>.trans (Iris.BIUpdate.mono ?_)
  rw [ownMtFrag_unit]
  refine (Iris.BI.sep_mono Iris.BI.sep_elim_left .rfl).trans ?_
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp).trans ?_
  refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)).trans ?_
  refine mtU_sep_pure_elim_l fun hphi => ?_
  have hwf1 : MtStateWfU ms1 := by
    have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
    have hlt : tid < ms.nextTid := by
      by_cases h : tid < ms.nextTid
      · exact h
      · exfalso; have := hwf.2.2.1 tid (Nat.le_of_not_lt h); rw [this] at hts; cases hts
    refine ⟨hwf.1, by rw [hmkMs_threads sve' 0]; simp [hne0.symm, hwf.2.1], fun t ht => ?_,
      fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_, by simp [ms1, mkMs, GhostMtState.exitThread],
      fun hge1 => by simp [ms1, mkMs, GhostMtState.exitThread] at hge1,
      GhostMtState.coupled_exitThread (mtStateWfU_coupled hwf) hl hrun (by simp [mkTs]),
      fun t ts0 ht0 => ?_,
      by change ms.shared.sharedSigPending = 0#64; exact mtStateWfU_sharedSigPending hwf,
      by change ms.shared.monoNs = none; exact mtStateWfU_monoNs hwf⟩
    · have hne : t ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ht)
      rw [hmkMs_threads sve' t]; simp [hne, hwf.2.2.1 t ht]
    · rw [hmkMs_threads sve' t] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact hwf.2.2.2.1 t ts0 ht0 hne_r
    · rw [hmkMs_threads sve' t] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0
        have hteq : t = tid := beq_iff_eq.mp h
        subst ht0; subst hteq; exact hwf.2.2.2.2.1 t ts hnem hts
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hwf.2.2.2.2.1 t ts0 hnem ht0
    · rw [hmkMs_threads sve' t] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0
        change ts.sigTrampolineDepth = 0
        exact mtStateWfU_sigTrampolineDepth hwf hts
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact mtStateWfU_sigTrampolineDepth hwf ht0
  have hterm1 : ms1.procStatus = .Running ∨
      ∃ term : TermOutcome, ProcessTerminated ms1.ms term ∧
        Φ_exit ms1.ms term (tr ++ mtStepEffects prog ms.ms os (mkMsRaw sve')) := by
    right
    let out := ProcessOutcome.ofOsState code ms1.toLinuxOsState
    have hout_eq : out = { exitCode := code, signal := none, stdout := outBytes,
                           stderr := errBytes, fs := (mkMsRaw sve').shared.fs } := by
      simp [out, ProcessOutcome.ofOsState, GhostMtState.toLinuxOsState, MtState.toLinuxOsState,
        ms1, hmkMs_ms, mkMsRaw, hout, herr]
    refine ⟨.exited out, Or.inl ⟨out, Or.inl ⟨code, by simp [ms1, hmkMs_ms, mkMsRaw, MtState.procStatus], rfl⟩, rfl⟩, ?_⟩
    rw [hout_eq, hmkMs_ms]; exact hphi
  have htn1 : threadNextU ms1 tid = .done := by simp [threadNextU, ms1, mkMs, GhostMtState.exitThread]
  have hchild1 : (if ms1.nextTid > ms.nextTid then threadContU .tot W ms1 ms.nextTid ⊤ else iprop(emp)) =
      iprop(emp) := by
    have hnot : ¬ (ms1.nextTid > ms.nextTid) := Nat.lt_irrefl _
    simp [hnot]
  have hwoken1 : (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms ms1 tid (ms.nextTid - 1) := by
    refine wokenRegsPoolU_trivial fun t _ _ hne => ?_
    unfold wokenRegOfThreadU
    rw [hmkMs_threads sve' t]
    simp only [hne, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    cases ms.threads t with
    | none => rfl
    | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
  refine Iris.BI.exists_intro_trans ms1 ?_
  refine mtU_sep_pure_intro_l ⟨hmkMs_ms sve', ghostMtStepRel_exitThread ms tid (mkTs sve') ms.shared.mem false (some (.Exited code))⟩ ?_
  rw [htn1, hchild1]
  have hsi1 :
      iprop(ownMtStateAuth (Extra := Extra) ms1 ∗
            (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (mkMsRaw sve')) rem') ∗
            ownSpawnAuth (mtIsMultiThreaded ms)) ⊢
        MtStateInterpU prog Φ_exit ms1 (tr ++ mtStepEffects prog ms.ms os (mkMsRaw sve')) := by
    have hmt1 : mtIsMultiThreaded ms1 = mtIsMultiThreaded ms := rfl
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)))).trans ?_
    rw [← hmt1]
    simpa only [ms1, mkMs, GhostMtState.exitThread, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] using
      (mtStateInterpU_intro (Extra := Extra) (prog := prog) (Φ_exit := Φ_exit) hwf1 hterm1)
  refine hsi1.trans ?_
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwoken1 .rfl)

/-! ### 5.3 First-Class OOM Stepping Rule (`wpStepMode_oom_gen`) -/

private theorem mtExitThreadStep_groupExit_and_self {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtExitThreadStep ms tid ts ms') :
    (ms'.shared.groupExit = ms.shared.groupExit ∨
      (∃ code, ms'.shared.groupExit = some (.Exited code)) ∨
      (∃ msg, ms'.shared.groupExit = some (.Exception msg))) ∧
    (∃ ts', ms'.threads tid = some ts') := by
  have ite_el {c : Prop} [Decidable c] {P1 P2 Q : Prop}
      (hi : if c then P1 else P2) (h1 : P1 → Q) (h2 : P2 → Q) : Q := by
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at hi; exact h1 hi
    · simp only [hc, ↓reduceIte] at hi; exact h2 hi
  unfold MtExitThreadStep at h
  rcases h with ⟨isLast, _, _, _, _, h⟩
  refine ite_el h
    (fun h => by
      subst h
      exact ⟨Or.inr (Or.inr ⟨"unmodeled partial-fault 4-byte user write",
        by simp [MtState.applyThreadSingle, CpuState.setStatus]⟩),
        by simp [MtState.applyThreadSingle]⟩)
    (fun h => by
      dsimp (config := { zetaHave := true }) only [] at h
      split at h
      · subst h
        exact ⟨Or.inr (Or.inr ⟨_, rfl⟩), ⟨_, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩⟩
      · subst h
        refine ⟨?_, ⟨_, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩⟩
        cases isLast
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · subst h
        refine ⟨?_, ⟨_, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩⟩
        cases isLast
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · rcases h with ⟨_, _, _, _, _, h⟩
        subst h
        refine ⟨?_, ⟨_, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩⟩
        cases isLast
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨_, rfl⟩))

private theorem mtFutexStep_groupExit_eq_or_exc {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (h : MtFutexStep ms tid ts ms') :
    ms'.shared.groupExit = ms.shared.groupExit ∨
      ∃ msg, ms'.shared.groupExit = some (.Exception msg) := by
  have ite_el {c : Prop} [Decidable c] {P1 P2 Q : Prop}
      (hi : if c then P1 else P2) (h1 : P1 → Q) (h2 : P2 → Q) : Q := by
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at hi; exact h1 hi
    · simp only [hc, ↓reduceIte] at hi; exact h2 hi
  unfold MtFutexStep at h
  refine ite_el h ?_
    (fun h => ite_el h ?_
      (fun h => ite_el h ?_
        (fun h => ite_el h ?_
          (fun h => by subst h; exact Or.inr ⟨_, rfl⟩))))
  · intro h
    refine ite_el h (fun h => by subst h; exact Or.inr ⟨_, rfl⟩) fun ⟨_, _, _, h⟩ => ?_
    refine ite_el h (fun h => by subst h; exact Or.inl rfl) fun h => ?_
    cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
        (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
    | errno _ => rw [hfk] at h; subst h; exact Or.inl rfl
    | trap _ => rw [hfk] at h; subst h; exact Or.inr ⟨_, rfl⟩
    | ok u =>
      cases u; rw [hfk] at h; dsimp only at h
      exact ite_el h (fun h => by subst h; exact Or.inl rfl)
        (fun h => ite_el h (fun h => by subst h; exact Or.inr ⟨_, rfl⟩)
          (fun h => ite_el h (fun h => by subst h; exact Or.inl rfl)
            (fun h => by subst h; exact Or.inl rfl)))
  · rintro ⟨_, _, _, h⟩
    refine ite_el h (fun h => by subst h; exact Or.inl rfl) fun h => ?_
    cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
        (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
    | errno _ => rw [hfk] at h; subst h; exact Or.inl rfl
    | trap _ => rw [hfk] at h; subst h; exact Or.inr ⟨_, rfl⟩
    | ok u => cases u; rw [hfk] at h; rcases h with ⟨_, _, _, _, _, rfl⟩; exact Or.inl rfl
  · rintro ⟨_, _, _, h⟩
    refine ite_el h (fun h => by subst h; exact Or.inl rfl) fun h => ?_
    cases hfk1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
        (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
    | errno _ => rw [hfk1] at h; subst h; exact Or.inl rfl
    | trap _ => rw [hfk1] at h; subst h; exact Or.inr ⟨_, rfl⟩
    | ok u1 =>
      cases u1; rw [hfk1] at h; dsimp only at h
      cases hfk2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x4)
          (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
      | errno _ => rw [hfk2] at h; subst h; exact Or.inl rfl
      | trap _ => rw [hfk2] at h; subst h; exact Or.inr ⟨_, rfl⟩
      | ok u2 =>
        cases u2; rw [hfk2] at h; dsimp only at h
        exact ite_el h (fun h => by subst h; exact Or.inl rfl)
          (fun h => ite_el h (fun h => by subst h; exact Or.inr ⟨_, rfl⟩)
            (fun h => ite_el h (fun h => by subst h; exact Or.inl rfl)
              (fun h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact Or.inl rfl)))
  · rintro ⟨_, _, _, h⟩
    cases hfk1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x0)
        (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
    | errno _ => rw [hfk1] at h; subst h; exact Or.inl rfl
    | trap _ => rw [hfk1] at h; subst h; exact Or.inr ⟨_, rfl⟩
    | ok u1 =>
      cases u1; rw [hfk1] at h; dsimp only at h
      cases hfk2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem ((ms.toThreadSingle ts).readReg64 Reg.x4)
          (((ms.toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) true with
      | errno _ => rw [hfk2] at h; subst h; exact Or.inl rfl
      | trap _ => rw [hfk2] at h; subst h; exact Or.inr ⟨_, rfl⟩
      | ok u2 =>
        cases u2; rw [hfk2] at h; dsimp only at h
        rcases hdec : futexWakeOpDecode (((ms.toThreadSingle ts).readReg64 Reg.x5).truncate 32) with
          ⟨opCode, cmpCode, oparg, cmparg⟩
        rw [hdec] at h; dsimp only at h
        cases hcomp : futexWakeOpCompute opCode 0#32 oparg with
        | none => rw [hcomp] at h; subst h; exact Or.inl rfl
        | some _ =>
          rw [hcomp] at h; dsimp only at h
          refine ite_el h (fun h => by subst h; exact Or.inl rfl)
            (fun h => ite_el h (fun h => by subst h; exact Or.inr ⟨_, rfl⟩) fun h => ?_)
          cases hcmp : futexWakeOpCmp cmpCode
              (ms.shared.mem.read32 ((ms.toThreadSingle ts).readReg64 Reg.x4)) cmparg with
          | none => rw [hcmp] at h; subst h; exact Or.inl rfl
          | some _ =>
            rw [hcmp] at h
            rcases h with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; exact Or.inl rfl

private theorem mtRetVal_groupExit {ms ms' : MtState} {os : Tid} {ts : ThreadState} {ret : BitVec 64}
    (h : mtRetVal ms os ts ret ms') : ms'.shared.groupExit = ms.shared.groupExit := by
  rcases h with ⟨_, _, _, rfl⟩; rfl

private theorem ite_elimU {c : Prop} [Decidable c] {P1 P2 Q : Prop}
    (hi : if c then P1 else P2) (h1 : P1 → Q) (h2 : P2 → Q) : Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at hi; exact h1 hi
  · simp only [hc, ↓reduceIte] at hi; exact h2 hi

private theorem forceSigsegvState_groupExit_ne_oom {ms : MtState} {ts : ThreadState} {msg : String}
    (hge' : (forceSigsegvState ms ts msg).shared.groupExit = some .OutOfMemory) : False := by
  unfold forceSigsegvState at hge'
  dsimp only at hge'
  split at hge' <;> cases hge'

private theorem mtDeliverSigStep_groupExit_ne_oom {ms ms' : MtState} {os : Tid} {ts : ThreadState}
    {sig : BitVec 32} (h_proc : ms.shared.groupExit = none)
    (h : MtDeliverSigStep ms os ts sig ms') (hge' : ms'.shared.groupExit = some .OutOfMemory) : False := by
  unfold MtDeliverSigStep at h
  extract_lets bit fromPriv privPending' sharedPending' sa at h
  cases h1 : (sig == LINUX_SIGKILL)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (sig == LINUX_SIGSTOP)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (sa.handler == SIG_IGN)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : (sa.handler == SIG_DFL)
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · subst h; cases hge'
          · split at h
            · subst h; exact forceSigsegvState_groupExit_ne_oom hge'
            · rcases h with ⟨_, _, _, _, _, hms'⟩
              have hge_eq : ms'.shared.groupExit = ms.shared.groupExit := by rw [hms']; rfl
              rw [hge_eq, h_proc] at hge'; cases hge'
        · simp only [h4, ↓reduceIte] at h
          cases hd : defaultSigDisposition sig <;> rw [hd] at h <;> dsimp only at h
          · subst h; rw [h_proc] at hge'; cases hge'
          · subst h; cases hge'
          · subst h; cases hge'
      · simp only [h3, ↓reduceIte] at h; subst h; rw [h_proc] at hge'; cases hge'
    · simp only [h2, ↓reduceIte] at h; subst h; cases hge'
  · simp only [h1, ↓reduceIte] at h; subst h; cases hge'

private theorem mtSigReturnStep_groupExit_ne_oom {ms ms' : MtState} {os : Tid} {ts : ThreadState}
    {ft : Bool} (h_proc : ms.shared.groupExit = none)
    (h : MtSigReturnStep ms os ts ms' ft) (hge' : ms'.shared.groupExit = some .OutOfMemory) : False := by
  unfold MtSigReturnStep at h; dsimp only at h
  split at h
  · subst h; exact forceSigsegvState_groupExit_ne_oom hge'
  · split at h
    · subst h; simp [MtState.setThread, h_proc] at hge'
    · split at h
      · subst h; exact forceSigsegvState_groupExit_ne_oom hge'
      · split at h
        · subst h; exact forceSigsegvState_groupExit_ne_oom hge'
        · subst h; simp [MtState.setThread, h_proc] at hge'
        · rcases h with ⟨_, _, _, rfl⟩; simp [MtState.setThread, h_proc] at hge'

private theorem mtFutexSignalWakeStep_groupExit_ne_oom {ms ms' : MtState} {os : Tid} {ts : ThreadState}
    {sig : BitVec 32} (h_proc : ms.shared.groupExit = none)
    (h : MtFutexSignalWakeStep ms os ts sig ms') (hge' : ms'.shared.groupExit = some .OutOfMemory) : False := by
  rcases h with ⟨_, _, _, rfl | ⟨_, _, _, _, _, rfl⟩⟩ <;> simp [MtState.setThread, h_proc] at hge'

private theorem mtClockGettimeStep_groupExit_ne_oom {ms ms' : MtState} {os : Tid} {ts : ThreadState}
    {ns : Nat} (h_proc : ms.shared.groupExit = none)
    (h : MtClockGettimeStep ms os ts ns ms') (hge' : ms'.shared.groupExit = some .OutOfMemory) : False := by
  unfold MtClockGettimeStep at h; dsimp only at h
  split at h
  · rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge'
  · rcases h with ⟨_, _, _, rfl⟩; simp [MtState.setThread, h_proc] at hge'

private theorem mtSvcStep_oom_inv {prog : Arm64.Program} {ms ms' : MtState} {os : Tid} {ts : ThreadState}
    (h_proc : ms.shared.groupExit = none)
    (h_svc : MtSvcStep prog ms os ts ms')
    (hge' : ms'.shared.groupExit = some .OutOfMemory) :
    ∃ s', evalSvcRel prog.svc (ms.toThreadSingle ts) s' ∧
      let ms1 := ms.applyThreadSingle os ts s' none true
      ms' = ms1 ∨
      ∃ bit : BitVec 64,
        ms' = {
          shared := { ms1.shared with sharedSigPending := ms1.shared.sharedSigPending &&& ~~~bit }
          threads := fun t => (ms1.threads t).map fun tts =>
            if tts.status == .Running then { tts with sigPending := tts.sigPending &&& ~~~bit } else tts
        } := by
  unfold MtSvcStep at h_svc; dsimp only at h_svc
  cases hthr : prog.threading with
  | singleThread =>
    simp only [hthr] at h_svc
    rcases h_svc with ⟨s', hev, rfl⟩
    exact ⟨s', hev, Or.inl rfl⟩
  | multiThread =>
    simp only [hthr] at h_svc
    generalize hnr_eq : (ms.toThreadSingle ts).readReg64 Reg.x8 = nr at h_svc
    by_cases h1 : (nr == SYS_CLONE) = true
    · simp only [h1, ↓reduceIte] at h_svc
      dsimp only [MtCloneStep] at h_svc
      split at h_svc
      · subst h_svc; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge'
      · rcases h_svc with ⟨_, _, _, h_svc⟩
        rcases h_svc with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, h_svc⟩
        · simp [MtState.setThread, h_proc] at hge'
        · split at h_svc
          · subst h_svc; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge'
          · rcases h_svc with ⟨_, _, _, _, rfl⟩; simp [h_proc] at hge'
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h2 : (nr == SYS_EXIT) = true
    · simp only [h2, ↓reduceIte] at h_svc
      rcases (mtExitThreadStep_groupExit_and_self h_svc).1 with hge_eq | ⟨_, hge_ex⟩ | ⟨_, hge_exc⟩
      · rw [hge_eq, h_proc] at hge'; cases hge'
      · rw [hge_ex] at hge'; cases hge'
      · rw [hge_exc] at hge'; cases hge'
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h3 : (nr == SYS_EXIT_GROUP) = true
    · simp only [h3, ↓reduceIte] at h_svc
      dsimp only [MtExitGroupStep] at h_svc
      rcases h_svc with ⟨_, _, _, rfl⟩; simp at hge'
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h4 : (nr == SYS_GETTID) = true
    · simp only [h4, ↓reduceIte] at h_svc
      rcases h_svc with ⟨_, _, _, rfl⟩; simp [MtState.setThread, h_proc] at hge'
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h5 : (nr == SYS_SET_TID_ADDRESS) = true
    · simp only [h5, ↓reduceIte] at h_svc
      rcases h_svc with ⟨_, _, _, rfl⟩; simp [MtState.setThread, h_proc] at hge'
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h6 : (nr == SYS_FUTEX) = true
    · simp only [h6, ↓reduceIte] at h_svc
      rcases mtFutexStep_groupExit_eq_or_exc h_svc with hge_eq | ⟨_, hge_exc⟩
      · rw [hge_eq, h_proc] at hge'; cases hge'
      · rw [hge_exc] at hge'; cases hge'
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h7 : (nr == SYS_TGKILL) = true
    · simp only [h7, ↓reduceIte] at h_svc
      unfold MtTgkillStep at h_svc
      refine ite_elimU h_svc (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
        ite_elimU h (fun h => ?_) (fun h => ?_)
      · cases hm : ms.threads ((ts.regs.read 1#5).truncate 32).toNat <;> rw [hm] at h <;> dsimp only at h
        · refine ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge')
            (fun h => by subst h; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge')
        · refine ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
            ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge')
              (fun h => by subst h; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge')
      · cases hm : ms.threads ((ts.regs.read 1#5).truncate 32).toNat <;> rw [hm] at h <;> dsimp only at h
        · rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge'
        · refine ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
            ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
            ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
            ite_elimU h (fun h => ?_) (fun h => ?_)
          · rcases h with ⟨_, s', hev, rfl⟩ | ⟨_, h⟩
            · exact ⟨s', hev, Or.inl rfl⟩
            · refine ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h => ?_
              rcases h with ⟨_, _, _, rfl⟩
              change ms.shared.groupExit = some .OutOfMemory at hge'
              rw [h_proc] at hge'; cases hge'
          · refine ite_elimU h (fun h => ?_)
              (fun h => by subst h; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge')
            refine ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h => ?_
            rcases h with ⟨_, _, _, hms'⟩
            by_cases hst : (((ts.regs.read 1#5).truncate 32).toNat == os) = true
            · simp only [hst, ↓reduceIte] at hms'; subst hms'
              change ms.shared.groupExit = some .OutOfMemory at hge'
              rw [h_proc] at hge'; cases hge'
            · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hms'; subst hms'
              change ms.shared.groupExit = some .OutOfMemory at hge'
              rw [h_proc] at hge'; cases hge'
    simp only [h7, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h8 : (nr == SYS_RT_SIGPROCMASK) = true
    · simp only [h8, ↓reduceIte] at h_svc
      unfold MtRtSigprocmaskStep at h_svc
      refine ite_elimU h_svc (fun h => by rcases h with ⟨s', hev, rfl⟩; exact ⟨s', hev, Or.inl rfl⟩) fun h =>
        ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
        ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
        ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
        ite_elimU h (fun h => by subst h; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge') fun h =>
        ite_elimU h (fun h => by rw [mtRetVal_groupExit h, h_proc] at hge'; cases hge') fun h =>
        ite_elimU h (fun h => by subst h; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge') fun h =>
        ite_elimU h (fun h => by subst h; simp [MtState.applyThreadSingle, CpuState.setStatus] at hge') fun h => ?_
      rcases h with ⟨_, _, _, rfl⟩
      change ms.shared.groupExit = some .OutOfMemory at hge'
      rw [h_proc] at hge'; cases hge'
    simp only [h8, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h9 : (nr == SYS_RT_SIGRETURN) = true
    · simp only [h9, ↓reduceIte] at h_svc
      exact False.elim (mtSigReturnStep_groupExit_ne_oom h_proc h_svc hge')
    simp only [h9, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h10 : ((nr == SYS_RT_SIGACTION) && isMtRtSigactionFlush (ms.toThreadSingle ts)) = true
    · simp only [h10, ↓reduceIte] at h_svc
      unfold MtRtSigactionFlushStep at h_svc; dsimp only at h_svc
      rcases h_svc with ⟨s', hev, rfl⟩
      exact ⟨s', hev, Or.inr ⟨_, rfl⟩⟩
    simp only [h10, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h11 : ((nr == SYS_CLOCK_GETTIME) && ms.shared.monoNs.isSome &&
        isMonotonicClockId ((ts.regs.read 0#5).truncate 32)) = true
    · simp only [h11, ↓reduceIte] at h_svc
      exact False.elim (mtClockGettimeStep_groupExit_ne_oom h_proc h_svc hge')
    simp only [h11, Bool.false_eq_true, ↓reduceIte] at h_svc
    by_cases h12 : (nr == SYS_TKILL) = true
    · simp only [h12, ↓reduceIte] at h_svc
      rcases h_svc with ⟨_, _, s', hev, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨s', hev, Or.inl rfl⟩
      · simp [MtState.applyThreadSingle, CpuState.setStatus] at hge'
    simp only [h12, Bool.false_eq_true, ↓reduceIte] at h_svc
    rcases h_svc with ⟨s', hev, rfl⟩
    exact ⟨s', hev, Or.inl rfl⟩

/-- Any `MtStep prog ms os ms'` transitioning into `groupExit = some .OutOfMemory` preserves the
    stepping thread's `fpcr` whenever `prog.svc` preserves `fpcr`. -/
theorem mtStep_oom_self_fpcr_eq_of_svc {prog : Arm64.Program} {ms ms' : MtState} {os : Tid}
    {ts ts' : ThreadState}
    (hsvc_fpcr : ∀ s s', evalSvcRel prog.svc s s' → s'.fpcr = s.fpcr)
    (hmt : MtStep prog ms os ms')
    (hge' : ms'.shared.groupExit = some .OutOfMemory)
    (hts : ms.threads os = some ts) (hts' : ms'.threads os = some ts') :
    ts'.fpcr = ts.fpcr := by
  have h_apply : ∀ {ts'' : ThreadState} {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool},
      (ms.applyThreadSingle os ts s' newMon invOthers).threads os = some ts'' →
      s'.fpcr = ts.fpcr → ts''.fpcr = ts.fpcr := by
    intro ts'' s' newMon invOthers h1 hfp
    unfold MtState.applyThreadSingle at h1
    cases invOthers <;>
      simp only [Bool.false_eq_true, ↓reduceIte, MtState.invalidateOtherMonitors, BEq.rfl, Option.some.injEq] at h1 <;>
      subst h1 <;> exact hfp
  cases hmt with
  | exec h_proc h_tid h_run h_awake h_fetch h_not_svc h_exec =>
    rename_i ts0 inst s'
    rw [hts] at h_tid; cases h_tid
    have hcore_fp : ∀ (s0 : State), s0.status = .Running → s0.fpcr = (ms.toThreadSingle ts).fpcr →
        (execInstCore inst s0).Rel s' → s'.fpcr = (ms.toThreadSingle ts).fpcr := by
      intro s0 hrun0 hfp0 hrel
      unfold execInstCore at hrel
      split at hrel
      · dsimp only [] at hrel
        split at hrel
        · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hfp0
        · split at hrel
          · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact hfp0
          · dsimp only [ExecResult.Rel] at hrel; rcases hrel with ⟨_, rfl⟩; exact hfp0
      · dsimp only [ExecResult.Rel] at hrel
        by_cases hfp_msr : ∃ rt, inst = .sysReg false 0x5a20#15 rt
        · rcases hfp_msr with ⟨rt, rfl⟩
          have hexec : execInstPure (.sysReg false 0x5a20#15 rt) s0 =
              if ((s0.readReg64 rt).truncate 32 &&& fpcrUnsupportedExtMask) != 0#32 then
                s0.setStatus (.Exception "unsupported FPCR extension bits")
              else
                (s0.setFpcr ((s0.readReg64 rt).truncate 32 &&& s0.cpu.fpcrWriteMask)).advancePC := by
            unfold execInstPure
            simp only [show (0x5a20#15 == 0x5e82#15) = false by decide,
              show (0x5a20#15 == 0x5a10#15) = false by decide,
              show (0x5a20#15 == 0x5a20#15) = true by decide,
              Bool.false_eq_true, ↓reduceIte]
          rw [hexec] at hrel
          split at hrel
          · rw [hrel]; exact hfp0
          · exfalso
            rw [hrel] at hge'
            simp [applyThreadExec, MtState.applyThreadSingle, CpuState.setFpcr,
              CpuState.advancePC, hrun0, h_proc] at hge'
        · rw [hrel, execInstPure_fpcr_eq _ fun rt hEq => hfp_msr ⟨rt, hEq⟩, hfp0]
    have hfp_eq : s'.fpcr = (ms.toThreadSingle ts).fpcr := by
      unfold execInst at h_exec
      cases hmp : (ms.toThreadSingle ts).sve.pendingMovprfx with
      | none =>
        rw [hmp] at h_exec; dsimp only [] at h_exec
        exact hcore_fp (ms.toThreadSingle ts) h_run rfl h_exec
      | some mp =>
        rw [hmp] at h_exec; dsimp only [] at h_exec
        split at h_exec
        · exact hcore_fp
            { ms.toThreadSingle ts with sve := { (ms.toThreadSingle ts).sve with pendingMovprfx := none } }
            h_run rfl h_exec
        · dsimp only [ExecResult.Rel] at h_exec; rw [h_exec]; rfl
    exact h_apply hts' hfp_eq
  | exec_svc h_proc h_tid h_run h_awake h_fetch h_no_mp h_svc =>
    rename_i ts0
    rw [hts] at h_tid; cases h_tid
    rcases mtSvcStep_oom_inv h_proc h_svc hge' with ⟨s', hev, rfl | ⟨bit, rfl⟩⟩
    · exact h_apply hts' (hsvc_fpcr _ _ hev)
    · simp only [Option.map_eq_some_iff] at hts'
      rcases hts' with ⟨ts1, hts1, rfl⟩
      split <;> exact h_apply (ts'' := ts1) hts1 (hsvc_fpcr _ _ hev)
  | exec_svc_movprfx _ _ _ _ _ _ =>
    simp [MtState.applyThreadSingle, CpuState.setStatus] at hge'
  | halt_unmapped _ _ _ _ _ _ =>
    simp [MtState.applyThreadSingle] at hge'
  | deliver_sig _ h_proc _ _ _ _ _ hdel =>
    exact False.elim (mtDeliverSigStep_groupExit_ne_oom h_proc hdel hge')
  | exec_rt_sigreturn_trampoline _ h_proc _ _ _ _ _ hsr =>
    exact False.elim (mtSigReturnStep_groupExit_ne_oom h_proc hsr hge')
  | futex_signal_wake _ h_proc _ _ _ _ hwk =>
    exact False.elim (mtFutexSignalWakeStep_groupExit_ne_oom h_proc hwk hge')
  | futex_spurious_wake h_proc _ _ _ _ _ =>
    simp [MtState.setThread, h_proc] at hge'
  | futex_deadlock_stutter h_proc _ _ _ _ _ =>
    simp [h_proc] at hge'

/-- Every `MtStep` transitioning into `groupExit = some .OutOfMemory` preserves the stepping
    thread's `pendingMovprfx = none`, hardware cache granules (`zvaGranule`, `cacheLine`),
    and its exclusive monitor (preserved or cleared). -/
private theorem mtStep_oom_self_movprfx_granules {prog : Arm64.Program} {ms ms' : MtState} {os : Tid}
    {ts ts' : ThreadState}
    (hmt : MtStep prog ms os ms')
    (hge' : ms'.shared.groupExit = some .OutOfMemory)
    (hts : ms.threads os = some ts) (hts' : ms'.threads os = some ts')
    (hmp0 : ts.sve.pendingMovprfx = none) :
    ts'.sve.pendingMovprfx = none ∧
      ms'.shared.zvaGranule = ms.shared.zvaGranule ∧
      ms'.shared.cacheLine = ms.shared.cacheLine ∧
      ms'.shared.cpu = ms.shared.cpu ∧
      (ts'.exclMon = none ∨ ts'.exclMon = ts.exclMon) := by
  have h_apply : ∀ {ts'' : ThreadState} {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool},
      (ms.applyThreadSingle os ts s' newMon invOthers).threads os = some ts'' →
      ts''.sve = s'.sve ∧ ts''.exclMon = newMon := by
    intro ts'' s' newMon invOthers h1
    unfold MtState.applyThreadSingle at h1
    cases invOthers <;>
      simp only [Bool.false_eq_true, ↓reduceIte, MtState.invalidateOtherMonitors, BEq.rfl, Option.some.injEq] at h1 <;>
      subst h1 <;> exact ⟨rfl, rfl⟩
  have hgran_core : ∀ (inst : Instr) (s s' : State),
      (execInstCore inst s).Rel s' →
      s'.zvaGranule = s.zvaGranule ∧ s'.cacheLine = s.cacheLine ∧ s'.cpu = s.cpu := fun inst s s' hrel => by
    unfold execInstCore at hrel
    split at hrel
    · dsimp only [] at hrel
      split at hrel
      · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact ⟨rfl, rfl, rfl⟩
      · split at hrel
        · dsimp only [ExecResult.Rel] at hrel; rw [hrel]; exact ⟨rfl, rfl, rfl⟩
        · dsimp only [ExecResult.Rel] at hrel; rcases hrel with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · dsimp only [ExecResult.Rel] at hrel
      rw [hrel]; exact ⟨execInstPure_zvaGranule inst s, execInstPure_cacheLine inst s, execInstPure_cpu inst s⟩
  cases hmt with
  | exec h_proc h_tid h_run h_awake h_fetch h_not_svc h_exec =>
    rename_i ts0 inst s'
    rw [hts] at h_tid; cases h_tid
    have hmp0_s : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmp0
    unfold execInst at h_exec
    rw [hmp0_s] at h_exec
    dsimp only [] at h_exec
    have ⟨hz, hc, hcpu⟩ := hgran_core inst (ms.toThreadSingle ts) s' h_exec
    have hmp' : s'.sve.pendingMovprfx = none := by
      unfold execInstCore at h_exec
      split at h_exec
      · dsimp only [] at h_exec
        split at h_exec
        · dsimp only [ExecResult.Rel] at h_exec; rw [h_exec]; exact hmp0_s
        · split at h_exec
          · dsimp only [ExecResult.Rel] at h_exec; rw [h_exec]; exact hmp0_s
          · dsimp only [ExecResult.Rel] at h_exec; rcases h_exec with ⟨_, rfl⟩; exact hmp0_s
      · dsimp only [ExecResult.Rel] at h_exec
        rw [h_exec]
        by_cases hnm : inst.isMovprfx = true
        · exfalso
          cases h1 : ms.shared.cpu.sve with
          | false =>
            have hst_exc : (execInstPure inst (ms.toThreadSingle ts)).status =
                .Exception "unimplemented ISA feature: FEAT_SVE" := by
              cases inst <;> first
              | (simp [Arm64.Instr.isMovprfx] at hnm; done)
              | (cases ‹SveInstr› <;> first
                | (simp [execInstPure, execSveInst, MtState.toThreadSingle, h1, CpuState.setStatus]; done)
                | (simp [Arm64.Instr.isMovprfx] at hnm; done))
            rw [h_exec] at hge'
            simp [applyThreadExec, MtState.applyThreadSingle, hst_exc] at hge'
          | true =>
            have hs_run : (execInstPure inst (ms.toThreadSingle ts)).status = .Running := by
              cases inst <;> first
              | (simp [Arm64.Instr.isMovprfx] at hnm; done)
              | (cases ‹SveInstr› <;> first
                | (simp [execInstPure, execSveInst, SveInstr.isSve2, Sve.execMemOrCtrl?,
                    Sve.execArith?, CpuState.advancePC, CpuState.writeZReg,
                    MtState.toThreadSingle, h1, h_run]; done)
                | (simp [Arm64.Instr.isMovprfx] at hnm; done))
            rw [h_exec] at hge'
            simp [applyThreadExec, MtState.applyThreadSingle, hs_run, h_proc] at hge'
        · exact execInstPure_pendingMovprfx_none inst hmp0_s (Bool.eq_false_iff.mpr hnm)
    have hmon_s' : s'.exclMon = none ∨ s'.exclMon = ts.exclMon := by
      unfold execInstCore at h_exec
      split at h_exec
      · dsimp only [] at h_exec
        split at h_exec
        · dsimp only [ExecResult.Rel] at h_exec; rw [h_exec]; exact Or.inr rfl
        · split at h_exec
          · dsimp only [ExecResult.Rel] at h_exec; rw [h_exec]; exact Or.inr rfl
          · dsimp only [ExecResult.Rel] at h_exec; rcases h_exec with ⟨_, rfl⟩; exact Or.inr rfl
      · dsimp only [ExecResult.Rel] at h_exec
        rw [h_exec]
        cases hld : isExclLoadInstrU inst with
        | false =>
          exact execInstPure_exclMon_none_or_eq inst (ms.toThreadSingle ts) hld
        | true =>
          exfalso
          have hno_oom : (execInstPure inst (ms.toThreadSingle ts)).status ≠ .OutOfMemory := by
            have hts_no : (ms.toThreadSingle ts).status ≠ .OutOfMemory := by
              change ts.status ≠ .OutOfMemory; rw [h_run]; intro h; cases h
            cases inst with
            | ldxr sz _ rn _ =>
              dsimp only [execInstPure]
              split
              · intro h; cases h
              · split
                · intro h; cases h
                · split
                  · intro h; cases h
                  · simpa [CpuState.advancePC, CpuState.setExclMon, CpuState.writeReg,
                      CpuState.writeReg64] using hts_no
            | ldxp sz _ rn _ _ =>
              dsimp only [execInstPure]
              split
              · intro h; cases h
              · split
                · intro h; cases h
                · split
                  · intro h; cases h
                  · simpa [CpuState.advancePC, CpuState.setExclMon, CpuState.writeReg,
                      CpuState.writeReg64] using hts_no
            | _ => simp [isExclLoadInstrU] at hld
          rw [h_exec] at hge'
          simp only [applyThreadExec, MtState.applyThreadSingle] at hge'
          cases hst' : (execInstPure inst (ms.toThreadSingle ts)).status with
          | OutOfMemory => exact hno_oom hst'
          | _ => rw [hst', h_proc] at hge'; cases hge'
    have ⟨hsve_eq, hmon_eq⟩ := h_apply hts'
    exact ⟨by rw [hsve_eq]; exact hmp', hz, hc, hcpu, by rw [hmon_eq]; exact hmon_s'⟩
  | exec_svc h_proc h_tid h_run h_awake h_fetch h_no_mp h_svc =>
    rename_i ts0
    rw [hts] at h_tid; cases h_tid
    have hsvc_ok : ∀ {ts'' : ThreadState} (s' : State), evalSvcRel prog.svc (ms.toThreadSingle ts) s' →
        (ms.applyThreadSingle os ts s' none true).threads os = some ts'' →
        ts''.sve.pendingMovprfx = none ∧
        (ms.applyThreadSingle os ts s' none true).shared.zvaGranule = ms.shared.zvaGranule ∧
        (ms.applyThreadSingle os ts s' none true).shared.cacheLine = ms.shared.cacheLine ∧
        (ms.applyThreadSingle os ts s' none true).shared.cpu = ms.shared.cpu ∧
        (ts''.exclMon = none ∨ ts''.exclMon = ts.exclMon) := by
      intro ts'' s' hev hts'_a
      rcases hev with ⟨sRaw, sve', _, _, hsve_mp, rfl⟩
      have ⟨hsve_eq, hmon_eq⟩ := h_apply hts'_a
      exact ⟨by rw [hsve_eq]; exact hsve_mp, rfl, rfl, rfl, Or.inl hmon_eq⟩
    rcases mtSvcStep_oom_inv h_proc h_svc hge' with ⟨s', hev, rfl | ⟨bit, rfl⟩⟩
    · exact hsvc_ok s' hev hts'
    · simp only [Option.map_eq_some_iff] at hts'
      rcases hts' with ⟨ts1, hts1, rfl⟩
      split <;> exact hsvc_ok (ts'' := ts1) s' hev hts1
  | exec_svc_movprfx _ _ _ _ _ _ =>
    simp [MtState.applyThreadSingle, CpuState.setStatus] at hge'
  | halt_unmapped _ _ _ _ _ _ =>
    simp [MtState.applyThreadSingle] at hge'
  | deliver_sig _ h_proc _ _ _ _ _ hdel =>
    exact False.elim (mtDeliverSigStep_groupExit_ne_oom h_proc hdel hge')
  | exec_rt_sigreturn_trampoline _ h_proc _ _ _ _ _ hsr =>
    exact False.elim (mtSigReturnStep_groupExit_ne_oom h_proc hsr hge')
  | futex_signal_wake _ h_proc _ _ _ _ hwk =>
    exact False.elim (mtFutexSignalWakeStep_groupExit_ne_oom h_proc hwk hge')
  | futex_spurious_wake h_proc _ _ _ _ _ =>
    simp [MtState.setThread, h_proc] at hge'
  | futex_deadlock_stutter h_proc _ _ _ _ _ =>
    simp [h_proc] at hge'

private theorem ownMtFrag_atTid_fragRegs_ne_emp {Extra : Nat → Iris.GFunctor}
    (t : Tid) (rb : MachineRegs) :
    ownMtFrag (Extra := Extra) (atTid t (fragRegs rb)) ≠ iprop(emp) := by
  intro heq
  have h1 : (ownMtFrag (Extra := Extra) (atTid t (fragRegs rb))).holds 0
      ⟨UORA.unit, UORA.unit_valid.validN⟩ := by
    rw [heq]; intro _ _; trivial
  obtain ⟨c, hc⟩ := h1
  have hunit : getUCMRASlot (Extra := Extra) 2 MachineGName UORA.unit = (UORA.unit : MtMachineUR) := rfl
  rw [hunit] at hc
  have hregs := congrArg (fun v : MtMachineUR => (v.frag.threads t).regs) hc
  have hl : ((UORA.unit : MtMachineUR).frag.threads t).regs = none := rfl
  have hr : (((◯V atTid t (fragRegs rb) : MtMachineUR) • c).frag.threads t).regs =
      ((atTid t (fragRegs rb)).threads t).regs • (c.frag.threads t).regs := rfl
  rw [hl, hr] at hregs
  have hat : ((atTid t (fragRegs rb)).threads t).regs = some (Iris.Excl.excl ⟨rb⟩) := by
    simp [atTid, fragRegs, toThreadCpu, fragRegsCore]
  rw [hat] at hregs
  cases hcr : (c.frag.threads t).regs <;> rw [hcr] at hregs <;> cases hregs

private theorem applyThreadSingle_threads_self (ms : MtState) (os : Tid) (ts : ThreadState)
    (s' : State) (m : Option ExclMonitor) (inv : Bool) :
    ∃ ts', (ms.applyThreadSingle os ts s' m inv).threads os = some ts' := by
  cases inv <;> simp [MtState.applyThreadSingle, MtState.invalidateOtherMonitors]

private theorem mtStep_oom_exists_self {prog : Arm64.Program} {ms ms' : MtState} {os : Tid}
    (hmt : MtStep prog ms os ms') (hge' : ms'.shared.groupExit = some .OutOfMemory) :
    ∃ ts', ms'.threads os = some ts' := by
  cases hmt with
  | exec _ _ _ _ _ _ _ =>
    exact applyThreadSingle_threads_self ..
  | exec_svc h_proc _ _ _ _ _ h_svc =>
    rcases mtSvcStep_oom_inv h_proc h_svc hge' with ⟨s', _, rfl | ⟨bit, rfl⟩⟩
    · exact applyThreadSingle_threads_self ..
    · obtain ⟨ts1, hts1⟩ := applyThreadSingle_threads_self ms os ‹ThreadState› s' none true
      exact ⟨if ts1.status == .Running then { ts1 with sigPending := ts1.sigPending &&& ~~~bit } else ts1, by
        dsimp only; rw [hts1]; rfl⟩
  | exec_svc_movprfx _ _ _ _ _ _ => simp [MtState.applyThreadSingle]
  | halt_unmapped _ _ _ _ _ _ => simp [MtState.applyThreadSingle]
  | deliver_sig _ h_proc _ _ _ _ _ hdel =>
    exact False.elim (mtDeliverSigStep_groupExit_ne_oom h_proc hdel hge')
  | exec_rt_sigreturn_trampoline _ h_proc _ _ _ _ _ hsr =>
    exact False.elim (mtSigReturnStep_groupExit_ne_oom h_proc hsr hge')
  | futex_signal_wake _ h_proc _ _ _ _ hwk =>
    exact False.elim (mtFutexSignalWakeStep_groupExit_ne_oom h_proc hwk hge')
  | futex_spurious_wake h_proc _ _ _ _ _ => simp [MtState.setThread, h_proc] at hge'
  | futex_deadlock_stutter h_proc _ _ _ _ _ => simp [h_proc] at hge'

/-- Every `GhostMtState` OOM transition preserves `MtMovprfxInv`, hardware cache granules
    (`zvaGranule`, `cacheLine`), and `ExclMonPreservedOrCleared`. -/
theorem mtStep_oom_movprfx_granules {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {ms ms' : GhostMtState} {tid os : Tid} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hwf' : MtStateWfU ms')
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hmt : MtStep prog ms.ms os ms'.ms)
    (hrel : GhostMtStepRel ms ms' tid) (hnext' : ms'.nextTid = ms.nextTid)
    (hself : ∀ ts', ms'.threads tid = some ts' → ms'.ms.threads os = some ts')
    (hwoken' : ∀ t, 1 ≤ t → t ≤ ms.nextTid - 1 → t ≠ tid →
      wokenRegOfThreadU (Extra := Extra) ms ms' tid t = iprop(emp))
    (hge' : ms'.shared.groupExit = some .OutOfMemory)
    (hmov : MtMovprfxInv ms) :
    MtMovprfxInv ms' ∧
      ms'.shared.zvaGranule = ms.shared.zvaGranule ∧
      ms'.shared.cacheLine = ms.shared.cacheLine ∧
      ms'.shared.cpu = ms.shared.cpu ∧
      ExclMonPreservedOrCleared ms ms' := by
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hmp0 : ts.sve.pendingMovprfx = none := hmov tid ts hts
  have hgran : ms'.shared.zvaGranule = ms.shared.zvaGranule ∧
      ms'.shared.cacheLine = ms.shared.cacheLine ∧
      ms'.shared.cpu = ms.shared.cpu := by
    obtain ⟨ts', hts'_ms⟩ := mtStep_oom_exists_self hmt hge'
    have h := mtStep_oom_self_movprfx_granules hmt hge' hts_ms hts'_ms hmp0
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine ⟨fun t ts' ht' => ?_, hgran.1, hgran.2.1, hgran.2.2, fun t ts' ht' => ?_⟩
  · by_cases hteq : t = tid
    · subst hteq
      exact (mtStep_oom_self_movprfx_granules hmt hge' hts_ms (hself ts' ht') hmp0).1
    · by_cases hlt : t < ms.nextTid
      · rcases hrel.2 t hteq hlt with heq | ⟨m1, m2, hinv⟩ | ⟨ts0, sve', h0, hts0_run, hts0_fw, hwk⟩ | ⟨ts0, uaddr2, h0, _, _, hreq⟩
        · rw [heq] at ht'; exact hmov t ts' ht'
        · rw [hinv, Option.map_eq_some_iff] at ht'
          obtain ⟨ts0, h0, rfl⟩ := ht'
          simpa [ThreadState.invalidateExclMonIfChanged] using hmov t ts0 h0
        · exfalso
          have h1 : 1 ≤ t := by
            cases t with
            | zero => rw [hwf.2.1] at h0; cases h0
            | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hw := hwoken' t h1 (Nat.le_sub_one_of_lt hlt) hteq
          have hbe : (ExecStatus.Running == ExecStatus.Running) = true := rfl
          simp only [wokenRegOfThreadU, hteq, ↓reduceIte, h0, hwk, hts0_run, hts0_fw, hbe,
            Bool.true_and, Option.isNone_none] at hw
          exact ownMtFrag_atTid_fragRegs_ne_emp t _ hw
        · rw [hreq] at ht'; cases ht'; exact hmov t ts0 h0
      · exfalso
        have hnone := hwf'.2.2.1 t (hnext'.symm ▸ Nat.le_of_not_lt hlt)
        rw [hnone] at ht'; cases ht'
  · by_cases hteq : t = tid
    · subst hteq
      rcases (mtStep_oom_self_movprfx_granules hmt hge' hts_ms (hself ts' ht') hmp0).2.2.2.2 with hnone | heq
      · exact Or.inl hnone
      · exact Or.inr ⟨ts, hts, heq⟩
    · by_cases hlt : t < ms.nextTid
      · rcases hrel.2 t hteq hlt with heq | ⟨m1, m2, hinv⟩ | ⟨ts0, sve', h0, _, _, hwk⟩ | ⟨ts0, uaddr2, h0, _, _, hreq⟩
        · exact Or.inr ⟨ts', heq ▸ ht', rfl⟩
        · rw [hinv, Option.map_eq_some_iff] at ht'
          obtain ⟨ts0, h0, rfl⟩ := ht'
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact Or.inl rfl
          | some mon0 =>
            dsimp only
            split
            · exact Or.inl rfl
            · exact Or.inr ⟨ts0, h0, hm0.symm⟩
        · rw [hwk] at ht'; cases ht'; exact Or.inl rfl
        · rw [hreq] at ht'; cases ht'; exact Or.inr ⟨ts0, h0, rfl⟩
      · exfalso
        have hnone := hwf'.2.2.1 t (hnext'.symm ▸ Nat.le_of_not_lt hlt)
        rw [hnone] at ht'; cases ht'

/-- Any `GhostMtState` transition stepping on `(tid, os)` into `groupExit = some .OutOfMemory`
    preserves `MtFpcrInv` whenever `prog.svc` preserves `fpcr`. -/
theorem mtStep_oom_fpcrInv_of_svc {prog : Arm64.Program} {ms ms' : GhostMtState} {tid os : Tid}
    {ts : ThreadState}
    (hsvc_fpcr : ∀ s s', evalSvcRel prog.svc s s' → s'.fpcr = s.fpcr)
    (hwf : MtStateWfU ms) (hwf' : MtStateWfU ms')
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hmt : MtStep prog ms.ms os ms'.ms)
    (hrel : GhostMtStepRel ms ms' tid) (hnext' : ms'.nextTid = ms.nextTid)
    (hself : ∀ ts', ms'.threads tid = some ts' → ms'.ms.threads os = some ts')
    (hge' : ms'.shared.groupExit = some .OutOfMemory)
    (hfpcr : MtFpcrInv ms) :
    MtFpcrInv ms' := by
  intro t ts' ht'
  by_cases hteq : t = tid
  · subst hteq
    have hts : ms.threads t = some ts := GhostMtState.threads_of_lthreads hl
    have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 t os ts hl hrun).2.2
    have hts'_ms : ms'.ms.threads os = some ts' := hself ts' ht'
    rw [mtStep_oom_self_fpcr_eq_of_svc hsvc_fpcr hmt hge' hts_ms hts'_ms]
    exact hfpcr t ts hts
  · by_cases hlt : t < ms.nextTid
    · rcases hrel.2 t hteq hlt with heq | ⟨m1, m2, hinv⟩ | ⟨ts0, sve', h0, _, _, hwk⟩ | ⟨ts0, uaddr2, h0, _, _, hreq⟩
      · rw [heq] at ht'; exact hfpcr t ts' ht'
      · rw [hinv, Option.map_eq_some_iff] at ht'
        obtain ⟨ts0, h0, rfl⟩ := ht'
        simpa [ThreadState.invalidateExclMonIfChanged] using hfpcr t ts0 h0
      · rw [hwk] at ht'; cases ht'
        exact hfpcr t ts0 h0
      · rw [hreq] at ht'; cases ht'
        exact hfpcr t ts0 h0
    · exfalso
      have hnone := hwf'.2.2.1 t (hnext'.symm ▸ Nat.le_of_not_lt hlt)
      rw [hnone] at ht'; cases ht'

/-- Every OOMing `MtStep Program.pureMem` transition preserves `MtFpcrInv`. -/
theorem mtStep_pureMem_oom_fpcrInv {ms ms' : GhostMtState} {tid os : Tid} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hwf' : MtStateWfU ms')
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hmt : MtStep Program.pureMem ms.ms os ms'.ms)
    (hrel : GhostMtStepRel ms ms' tid) (hnext' : ms'.nextTid = ms.nextTid)
    (hself : ∀ ts', ms'.threads tid = some ts' → ms'.ms.threads os = some ts')
    (hge' : ms'.shared.groupExit = some .OutOfMemory)
    (hfpcr : MtFpcrInv ms) :
    MtFpcrInv ms' :=
  mtStep_oom_fpcrInv_of_svc (fun _ _ h => evalSvcRel_standard_fpcr_eq h)
    hwf hwf' hl hrun hmt hrel hnext' hself hge' hfpcr

/-- General stepping rule for any instruction or syscall that transitions directly to
    `.OutOfMemory` (`ms'.shared.groupExit = some .OutOfMemory`), discharging the process via the
    first-class `TermOutcome.oom` postcondition `Φ_exit ms' (.oom (ProcessOomOutcome.ofOsState ms'.toLinuxOsState)) tr'`.
    Proved once on `.tot` and valid for BOTH `twp` and `wp`. -/
theorem wpStepMode_oom_gen {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Pre P_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hstep_oom : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (_tr : List Arm64.Effect),
      MtStateWfU ms →
      ms.shared.groupExit = none →
      ms.lthreads tid = some (os, ts) →
      ts.status = .Running →
      ts.pc = pc →
      ts.futexWait = none →
      iprop(Pre ∗ ownMtStateAuth ms) ⊢
        ⌜(∃ ms'_raw, MtStep prog ms.ms os ms'_raw) ∧
         ∀ ms'_raw, MtStep prog ms.ms os ms'_raw →
           ∃ ms' : GhostMtState,
             ms'.ms = ms'_raw ∧
             GhostMtStepRel ms ms' tid ∧
             ms'.shared.groupExit = some .OutOfMemory ∧
             ms'.nextTid = ms.nextTid ∧
             (∀ ts', ms'.threads tid = some ts' → ms'_raw.threads os = some ts') ∧
             UserVaMapped ms'.shared.mem ∧
             MtSigStateInv ms' ∧
             MtStateWfU ms' ∧
             (∀ t, 1 ≤ t → t ≤ ms.nextTid - 1 → t ≠ tid →
               wokenRegOfThreadU (Extra := Extra) ms ms' tid t = iprop(emp)) ∧
             (∀ f_frame : MtMachineFrag,
               UserVaMapped ms.shared.mem → MtSigStateInv ms →
               MtMachineRelProp ms f_frame → MtMachineRelProp ms' f_frame) ∧
             (∀ f_frame : MtMachineFrag, MtDitRel ms f_frame → MtDitRel ms' f_frame)⌝)
    (hTc : ∀ (os : Tid) (ms ms' : MtState) (tr : List Arm64.Effect) (rem : Nat),
      MtStep prog ms os ms' →
      ms'.shared.groupExit = some .OutOfMemory →
      iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ P_tc) ⊢
        |==> iprop(⌜Φ_exit ms' (.oom (ProcessOomOutcome.ofOsState ms'.toLinuxOsState))
                     (tr ++ mtStepEffects prog ms os ms')⌝ ∗
                   ∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms os ms') rem'))
    (hfpcr_oom : ∀ (ms ms' : GhostMtState) (os : Tid) (ts : ThreadState),
      MtStateWfU ms → MtStateWfU ms' →
      ms.lthreads tid = some (os, ts) → ts.status = .Running →
      MtStep prog ms.ms os ms'.ms →
      GhostMtStepRel ms ms' tid → ms'.nextTid = ms.nextTid →
      (∀ ts', ms'.threads tid = some ts' → ms'.ms.threads os = some ts') →
      ms'.shared.groupExit = some .OutOfMemory →
      MtFpcrInv ms → MtFpcrInv ms' := by
      intro ms ms' os ts hwf hwf' hl hrun hmt hrel hnext' hself hge' hfpcr
      exact mtStep_pureMem_oom_fpcrInv hwf hwf' hl hrun hmt hrel hnext' hself hge' hfpcr) :
    iprop(Pre ∗ P_tc) ⊢ wpStepMode m prog Φ_exit tid E pc W := by
  refine Iris.BI.Entails.trans ?_ wpStepMode_tot_to_mode
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc hawake => ?_
  have hagree :
      iprop((Pre ∗ P_tc) ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        ⌜MtMovprfxInv ms ∧
         (∃ ms'_raw, MtStep prog ms.ms os ms'_raw) ∧
         ∀ ms'_raw, MtStep prog ms.ms os ms'_raw →
           ∃ ms' : GhostMtState,
             ms'.ms = ms'_raw ∧
             GhostMtStepRel ms ms' tid ∧
             ms'.shared.groupExit = some .OutOfMemory ∧
             ms'.nextTid = ms.nextTid ∧
             (∀ ts', ms'.threads tid = some ts' → ms'_raw.threads os = some ts') ∧
             UserVaMapped ms'.shared.mem ∧
             MtSigStateInv ms' ∧
             MtStateWfU ms' ∧
             (∀ t, 1 ≤ t → t ≤ ms.nextTid - 1 → t ≠ tid →
               wokenRegOfThreadU (Extra := Extra) ms ms' tid t = iprop(emp)) ∧
             (∀ f_frame : MtMachineFrag,
               UserVaMapped ms.shared.mem → MtSigStateInv ms →
               MtMachineRelProp ms f_frame → MtMachineRelProp ms' f_frame) ∧
             (∀ f_frame : MtMachineFrag, MtDitRel ms f_frame → MtDitRel ms' f_frame)⌝ := by
    refine (Iris.BI.and_intro
      ((Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left).trans (ownMtStateAuth_movprfxInv ms))
      ((Iris.BI.sep_mono Iris.BI.sep_elim_left Iris.BI.sep_elim_left).trans
        (hstep_oom ms os ts tr hwf hge hl hrun hpc hawake))).trans ?_
    exact Iris.BI.pure_elim_left fun hmov => Iris.BI.pure_elim' fun h => Iris.BI.pure_intro ⟨hmov, h⟩
  refine (assert_pure_mtU hagree).trans (mtU_sep_pure_elim_l fun ⟨hmov_inv, hprog, hall⟩ => ?_)
  refine mtU_sep_pure_intro_l hprog ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  obtain ⟨ms', hms'_eq, hrel_step, hge', hnext', hself, hva', hsig', hwf', hwoken', hrel', hdit'⟩ := hall ms'_raw hmt
  have hmt' : MtStep prog ms.ms os ms'.ms := hms'_eq.symm ▸ hmt
  have hself' : ∀ ts', ms'.threads tid = some ts' → ms'.ms.threads os = some ts' :=
    fun ts' h => hms'_eq.symm ▸ hself ts' h
  have ⟨hmov', hzva', hcl', hcpu', hmon_oom⟩ :=
    mtStep_oom_movprfx_granules (Extra := Extra) hwf hwf' hl hrun hmt' hrel_step hnext' hself' hwoken' hge' hmov_inv
  have hupd_m := ownMtStateAuth_update_alloc (Extra := Extra) (ms := ms) (ms' := ms') (f' := {})
    hva' hsig' (fun ff hva hsig hrel => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      exact hrel' ff hva hsig hrel)
    mtTpidrDiscardOnly_unit (fun ff hdit => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      exact hdit' ff hdit)
    (hfpcr' := hfpcr_oom ms ms' os ts hwf hwf' hl hrun hmt' hrel_step hnext' hself' hge')
    (hmov' := fun _ => hmov')
    (hhw' := fun ff _ hhw => by
      have hunit : ({} : MtMachineFrag) = UORA.unit := rfl
      rw [hunit, UORA.unit_left_id]
      exact mtHwMonRel_conc_of_shared_eq hzva' hcl' hmon_oom hhw (hcpu := hcpu'))
  have hupd_tc :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
        |==> iprop(⌜Φ_exit ms'_raw (.oom (ProcessOomOutcome.ofOsState ms'_raw.toLinuxOsState))
                     (tr ++ mtStepEffects prog ms.ms os ms'_raw)⌝ ∗
                   ∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem') :=
    sep_exists_elim_lU fun rem => hTc os ms.ms ms'_raw tr rem hmt (hms'_eq ▸ hge')
  have hre :
      iprop((Pre ∗ P_tc) ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop(ownMtStateAuth ms ∗
              ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
              ownSpawnAuth (mtIsMultiThreaded ms)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_elim_right
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))).trans ?_
    calc iprop(P_tc ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (∃ rem : Nat, ownTraceChanAuth tr rem))
        ⊢ iprop(ownMtStateAuth ms ∗ P_tc ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem)) :=
          Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
      _ ⊢ iprop(ownMtStateAuth ms ∗
                ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
                ownSpawnAuth (mtIsMultiThreaded ms)) := by
          refine Iris.BI.sep_mono .rfl ?_
          refine (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans ?_
          exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
  refine hre.trans ?_
  refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono hupd_tc .rfl)).trans ?_
  refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_) |>.trans Iris.BIUpdate.trans
  refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans bupd_frame_lU
  |>.trans (Iris.BIUpdate.mono ?_)
  rw [ownMtFrag_unit]
  refine (Iris.BI.sep_mono Iris.BI.sep_elim_left .rfl).trans ?_
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp).trans ?_
  refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)).trans ?_
  refine mtU_sep_pure_elim_l fun hphi => ?_
  have hterm' : ms'.procStatus = .Running ∨
      ∃ term : TermOutcome, ProcessTerminated ms'.ms term ∧
        Φ_exit ms'.ms term (tr ++ mtStepEffects prog ms.ms os ms'_raw) :=
    Or.inr ⟨.oom (ProcessOomOutcome.ofOsState ms'.toLinuxOsState),
      Or.inr ⟨by simp [MtState.procStatus, SharedLinuxState.procStatus, hge'], rfl⟩, by
        rw [show ms'.toLinuxOsState = ms'_raw.toLinuxOsState by rw [GhostMtState.toLinuxOsState, hms'_eq], hms'_eq]
        exact hphi⟩
  have htn' : threadNextU ms' tid = .done := by simp [threadNextU, hge']
  have hchild' : (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else iprop(emp)) =
      iprop(emp) := by
    rw [hnext']; simp
  have hmt_flag' : mtIsMultiThreaded ms' = mtIsMultiThreaded ms := by
    unfold mtIsMultiThreaded; rw [hnext']
  refine Iris.BI.exists_intro_trans ms' ?_
  refine mtU_sep_pure_intro_l ⟨hms'_eq, hrel_step⟩ ?_
  rw [htn', hchild']
  have hsi' :
      iprop(ownMtStateAuth (Extra := Extra) ms' ∗
            (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem') ∗
            ownSpawnAuth (mtIsMultiThreaded ms)) ⊢
        MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) := by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)))).trans ?_
    rw [← hmt_flag']
    simpa only [hge', Option.isNone_some, Bool.false_eq_true, ↓reduceIte] using
      (mtStateInterpU_intro (Extra := Extra) (prog := prog) (Φ_exit := Φ_exit) hwf' hterm')
  refine hsi'.trans ?_
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl ?_)
  exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPoolU_trivial hwoken') .rfl)

/-! ### 5.4 First-Spawn `SYS_clone` Rule (`wpStepMode_clone_first`) -/

private theorem machineRegsOfThread_write_x0U (ts : ThreadState) (x0Val : BitVec 64)
    (pc' : BitVec 64) (mon' : Option ExclMonitor) (cct' : Option (BitVec 64))
    (st' : ExecStatus) (fw' : Option (BitVec 64)) (sve' : SveState) :
    machineRegsOfThread { ts with
      regs := ts.regs.write 0#5 x0Val
      pc := pc'
      exclMon := mon'
      clearChildTid := cct'
      status := st'
      futexWait := fw'
      sve := sve' } =
      { machineRegsOfThread ts with x0 := x0Val } := by
  unfold machineRegsOfThread MachineRegs.ofState MtState.toThreadSingle
  apply MachineRegs.ext <;> simp [RegFile.read, RegFile.write]

private theorem machineRegsOfThread_write_x0_spU (ts : ThreadState) (x0Val spVal pc' tp' : BitVec 64)
    (ef' : List Bool) (sve' : SveState) (mon' : Option ExclMonitor) (st' : ExecStatus)
    (sas' : SigAltStack) (spnd' : BitVec 64) (cct' fw' : Option (BitVec 64)) :
    machineRegsOfThread { ts with
      regs := ts.regs.write 0#5 x0Val
      sp := spVal
      pc := pc'
      tpidrEl0 := tp'
      exclFails := ef'
      sve := sve'
      exclMon := mon'
      status := st'
      sigAltStack := sas'
      sigPending := spnd'
      clearChildTid := cct'
      futexWait := fw' } =
      { machineRegsOfThread ts with x0 := x0Val, sp := spVal } := by
  unfold machineRegsOfThread MachineRegs.ofState MtState.toThreadSingle
  apply MachineRegs.ext <;> simp [RegFile.read, RegFile.write]

private theorem mtSigStateInv_setThreadU {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    (hsig : MtSigStateInv ms) (hts : ms.threads tid = some ts)
    (hsp : ts'.sigPending = ts.sigPending) (hsm : ts'.sigMask = ts.sigMask) :
    MtSigStateInv (ms.setThread tid ts') := by
  refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
  rw [GhostMtState.threads_setThread] at ht0
  by_cases h : (t == tid) = true
  · simp only [h, ↓reduceIte, Option.some.injEq] at ht0
    subst ht0
    simpa [hsp, hsm] using hsig.2 tid ts hts
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0
    exact hsig.2 t ts0 ht0

private theorem mtMachineRelProp_setThread_regsU {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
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
  intro ff ⟨hT, hSh, hL, hIc, hzva, hcl⟩
  have htid_regs : ((atTid tid (fragRegs rb) • ff).threads tid).regs =
      some (Iris.Excl.excl (DiscreteVal.mk rb)) • (ff.threads tid).regs := by
    simp [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore]
  have htid_ne : (atTid tid (fragRegs rb) • ff).threads tid ≠ {} := by
    intro h0
    have hr := congrArg ThreadCpuFrag.regs h0
    rw [htid_regs] at hr
    cases hfr : (ff.threads tid).regs <;> simp [hfr, ORA.op, optionOp] at hr
  obtain ⟨ts0, hts0, htr0⟩ := hT tid htid_ne
  rw [hts] at hts0; cases hts0
  have hfr_none : (ff.threads tid).regs = none :=
    (exclOptRel_op_some_frame_none (htid_regs ▸ htr0.1)).1
  have hl : (atTid tid (fragRegs rb') • ff).linux = (atTid tid (fragRegs rb) • ff).linux := rfl
  refine ⟨fun t hne => ?_, hl ▸ hSh, ?_, hIc, hzva, hcl⟩
  · by_cases ht : t = tid
    · subst ht
      refine ⟨ts', by simp [GhostMtState.threads_setThread], ?_⟩
      refine ⟨?_,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore, htp] using htr0.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore, hef] using htr0.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore, hsas] using htr0.2.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore, hsm] using htr0.2.2.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore, hsp] using htr0.2.2.2.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2⟩
      simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte,
        ThreadCpuFrag.op_regs, toThreadCpu, fragRegs, fragRegsCore, hfr_none]
      exact hrb'
    · have heq1 : (atTid tid (fragRegs rb') • ff).threads t = ff.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
        exact UORA.unit_left_id
      have heq2 : (atTid tid (fragRegs rb) • ff).threads t = ff.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
        exact UORA.unit_left_id
      rw [heq1] at hne ⊢
      rw [← heq2] at hne
      obtain ⟨ts1, hts1, hcpu1⟩ := hT t hne
      rw [heq2] at hcpu1
      exact ⟨ts1, by simp [GhostMtState.threads_setThread, ht, hts1], hcpu1⟩
  · rw [hl]
    exact (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := (ms.setThread tid ts').toLinuxOsState)
      rfl rfl rfl rfl rfl rfl hSh).mp hL

/-- Shared internal `SYS_clone` (`220`) stepping core parameterized over an arbitrary stopping
    predicate `stop`, spawn resource `spawnIn`, and logical child-TID predicate `tidPred`.
    The parent receives an existential OS TID `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`) in `X0`,
    while the child runs under a fresh logical TID `childTid` (`childTid ≠ tid ∧ tidPred childTid`). -/
private theorem wpOneStepModeStop_clone_core {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {spawnIn P_tc Q_tc : MtIPropFor Extra} {tidPred : Tid → Prop}
    {childWp : WpCarrier Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hspawn_agree : ∀ ms : GhostMtState, MtStateWfU ms →
      iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ spawnIn) ⊢
        ⌜tidPred ms.nextTid⌝)
    (hspawn_upd : ∀ ms : GhostMtState, MtStateWfU ms →
      iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ spawnIn) ⊢
        |==> iprop(ownSpawnAuth true ∗ multiThreaded ∗ multiThreaded))
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          spawnIn ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜childTid ≠ tid ∧ tidPred childTid⌝ -∗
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
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                spawnIn ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           Post (.runnable (pc + 4#64)))) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  intro childRb childTp
  refine Iris.BI.Entails.trans ?_ wpOneStepModeStop_tot_to_mode
  let childSpec : MtIPropFor Extra :=
    iprop(∀ childTid : Tid, ⌜childTid ≠ tid ∧ tidPred childTid⌝ -∗
          (multiThreaded ∗
           regsOwnAt childTid childRb ∗
           tpidrOwnAt childTid .discard childTp ∗
           ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
           ownMtFrag (atTid childTid (fragSigMask sm)) ∗
           ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
           exclMonAt childTid none) -∗ childWp childTid ⊤ (pc + 4#64))
  let parentCont : MtIPropFor Extra :=
    iprop((tpidrOwnAt tid dq tp ∗
           ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
           ownMtFrag (atTid tid (fragSigMask sm)) ∗
           Q_tc ∗
           ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
               regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
            (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
               spawnIn ∗ regsOwnAt tid { rb with x0 := err }))) -∗
          Post (.runnable (pc + 4#64)))
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc hawake => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos : ms.osTid tid = some os := GhostMtState.osTid_of_lthreads hl
  have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  have hagree :
      iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
             regsOwnAt tid rb ∗
             tpidrOwnAt tid dq tp ∗
             ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
             ownMtFrag (atTid tid (fragSigMask sm)) ∗
             spawnIn ∗
             P_tc ∗ childSpec ∗ parentCont) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         prog.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) ∧
         machineRegsOfThread ts = rb ∧
         ts.tpidrEl0 = tp ∧ ts.sigMask = sm ∧
         tidPred ms.nextTid⌝ := by
    have hmachine :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               tpidrOwnAt tid dq tp ∗
               ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
               ownMtFrag (atTid tid (fragSigMask sm)) ∗
               spawnIn ∗
               P_tc ∗ childSpec ∗ parentCont) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          iprop(ownMtStateAuth ms ∗
                ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU)) •
                  (atTid tid (fragRegs rb) •
                   (atTid tid (fragTpidr dq tp) •
                    (atTid tid (fragSigAltStack sas) • atTid tid (fragSigMask sm)))))) := by
      unfold regsOwnAt tpidrOwnAt
      rw [ownMtFrag_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))))
        Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
    have hspawn :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               tpidrOwnAt tid dq tp ∗
               ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
               ownMtFrag (atTid tid (fragSigMask sm)) ∗
               spawnIn ∗
               P_tc ∗ childSpec ∗ parentCont) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          (⌜tidPred ms.nextTid⌝ : MtIPropFor Extra) := by
      have hdrop_s :
          iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
                 regsOwnAt tid rb ∗ tpidrOwnAt tid dq tp ∗
                 ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗
                 spawnIn ∗ P_tc ∗ childSpec ∗ parentCont) ∗
                ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
            iprop(ownSpawnAuth (mtIsMultiThreaded ms) ∗ spawnIn) := by
        refine (Iris.BI.sep_mono
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
              (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)))))
          (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans Iris.BI.sep_comm.mp
      exact hdrop_s.trans (hspawn_agree ms hwf)
    refine (Iris.BI.and_intro (hmachine.trans (ownMtStateAuth_frag_agree ms _))
      (Iris.BI.and_intro (hmachine.trans (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))
        hspawn)).trans ?_
    refine Iris.BI.pure_elim_left fun ⟨hva, hsig, hrel⟩ =>
      Iris.BI.pure_elim_left fun hmov_inv => Iris.BI.pure_elim' fun hpred => ?_
    have hfetch := fetchState_of_mtRelU (prog := prog) hts hpc halign decode_svc0WordU hrel
    have hrest1 := mtMachineRelProp_mono_rightU hrel
    have hs1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrest1).2.1
    simp only [projectTid_op, projectTid_atTid] at hs1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hs1.1).2
    have hrest2 := mtMachineRelProp_mono_rightU hrest1
    have htp_eq : ts.tpidrEl0 = tp := by
      have h2 := mtMachineRelProp_mono_left hrest2
      have hne : (atTid tid (fragTpidr dq tp)).threads tid ≠ {} := by
        intro h0; have := congrArg ThreadCpuFrag.tpidr h0
        simp [atTid, toThreadCpu, fragTpidr] at this
      obtain ⟨ts0, hts0, htr0⟩ := h2.1 tid hne
      rw [hts] at hts0; cases hts0
      have ht0 : DfracAgreeOptRel ts.tpidrEl0 (some (dq, Iris.toAgree ⟨tp⟩)) := by
        simpa [atTid, toThreadCpu, fragTpidr, fragTpidrCore] using htr0.2.1
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨ts.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) ht0.2)
      cases heq; rfl
    have hrest3 := mtMachineRelProp_mono_rightU hrest2
    have hrest4 := mtMachineRelProp_mono_rightU hrest3
    have hsm_eq : ts.sigMask = sm := by
      have hne : (atTid tid (fragSigMask sm)).threads tid ≠ {} := by
        intro h0; have := congrArg ThreadCpuFrag.sigMask h0
        simp [atTid, toThreadCpu, fragSigMask] at this
      obtain ⟨ts0, hts0, htr0⟩ := hrest4.1 tid hne
      rw [hts] at hts0; cases hts0
      simpa [atTid, toThreadCpu, fragSigMask, ExclOptRel] using htr0.2.2.2.2.1
    exact Iris.BI.pure_intro ⟨hva, hsig, hmov_inv, hfetch, hrb, htp_eq, hsm_eq, hpred⟩
  refine (assert_pure_mtU hagree).trans
    (mtU_sep_pure_elim_l fun ⟨hva, hsig, hmov_inv, hfetch, hrb, htp_eq, hsm_eq, hpred⟩ => ?_)
  have hmov_ts : ts.sve.pendingMovprfx = none := hmov_inv tid ts hts
  let childTid : Tid := ms.nextTid
  have hchild_ge2 : 2 ≤ childTid := hwf.1
  have hchild_none : ms.threads childTid = none := hwf.2.2.1 childTid (Nat.le_refl _)
  have hchild_ne : childTid ≠ tid := by
    intro heq; rw [heq, hts] at hchild_none; cases hchild_none
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_CLONE := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; exact hnr
  have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = rb.x1 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = rb.x3 := by
    rw [← MachineRegs.readReg64_ofState, ← machineRegsOfThread_eq_toThreadSingle, hrb]; rfl
  have hsp_eq : ts.sp = rb.sp := by
    have h1 := congrArg MachineRegs.sp hrb
    simpa [machineRegsOfThread, MachineRegs.ofState, MtState.toThreadSingle] using h1
  let setTls : Bool := (rb.x0 &&& CLONE_SETTLS) != 0#64
  let mkParentFail (err : BitVec 64) (sveP : SveState) : ThreadState :=
    { ts with regs := ts.regs.write 0#5 err, pc := ts.pc + 4#64, exclMon := none, sve := sveP }
  let mkParent (retTid : Tid) (sveP : SveState) : ThreadState :=
    { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 retTid), pc := ts.pc + 4#64, exclMon := none, sve := sveP }
  let mkChild (ef : List Bool) (sveC : SveState) : ThreadState := {
    ts with
    regs := ts.regs.write 0#5 0#64
    sp := if rb.x1 == 0#64 then ts.sp else rb.x1
    pc := ts.pc + 4#64
    tpidrEl0 := if setTls then rb.x3 else ts.tpidrEl0
    exclFails := ef
    sve := sveC
    exclMon := none
    status := .Running
    sigAltStack := {}
    sigPending := 0#64
    sigTrampolineDepth := 0
    clearChildTid := none
    futexWait := none }
  let mkMsRaw (retTid : Tid) (ef : List Bool) (sveP sveC : SveState) : MtState := {
    shared := ms.shared
    threads := fun t =>
      if t == retTid then some (mkChild ef sveC)
      else if t == os then some (mkParent retTid sveP)
      else ms.ms.threads t }
  have hsvc_iff : ∀ ms'_raw, MtSvcStep prog ms.ms os ts ms'_raw ↔
      ∃ sveP : SveState, sveP.vlLen = ts.sve.vlLen ∧ sveP.pendingMovprfx = none ∧
        ((∃ err : BitVec 64, (err = -Arm64.EAGAIN ∨ err = -ENOMEM) ∧
            ms'_raw = ms.ms.setThread os (mkParentFail err sveP)) ∨
         (∃ retTid : Tid,
           retTid ≠ 0 ∧ retTid ≠ mainTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT ∧
           (∀ ts', ms.ms.threads retTid = some ts' → ts'.status ≠ .Running) ∧
           ∃ (ef : List Bool) (sveC : SveState), sveC.vlLen = ts.sve.vlLen ∧ sveC.pendingMovprfx = none ∧
             ms'_raw = mkMsRaw retTid ef sveP sveC)) := fun ms'_raw => by
    unfold MtSvcStep MtCloneStep cloneFlagsUnsupported cloneAllocAndPtid
    simp only [hthreads, hx8, hx0, hx1, hx3, beq_self_eq_true, ↓reduceIte,
      hflags, hsupp, bne_self_eq_false, Bool.false_eq_true, hnoPtid, hnoClrCtid,
      Bool.false_and, Bool.or_self]
    rfl
  have hstep0 : MtStep prog ms.ms os (ms.ms.setThread os (mkParentFail (-Arm64.EAGAIN) ts.sve)) :=
    MtStep.exec_svc hge hts_ms hrun hawake hfetch hmov_ts
      ((hsvc_iff _).mpr ⟨ts.sve, rfl, hmov_ts, Or.inl ⟨-Arm64.EAGAIN, Or.inl rfl, rfl⟩⟩)
  refine mtU_sep_pure_intro_l ⟨ms.ms.setThread os (mkParentFail (-Arm64.EAGAIN) ts.sve), hstep0⟩ ?_
  refine Iris.BI.forall_intro fun ms'_raw => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  have hex : ∃ sveP : SveState, sveP.vlLen = ts.sve.vlLen ∧ sveP.pendingMovprfx = none ∧
      ((∃ err : BitVec 64, (err = -Arm64.EAGAIN ∨ err = -ENOMEM) ∧
          ms'_raw = ms.ms.setThread os (mkParentFail err sveP)) ∨
       (∃ retTid : Tid,
         retTid ≠ 0 ∧ retTid ≠ mainTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT ∧
         (∀ ts', ms.ms.threads retTid = some ts' → ts'.status ≠ .Running) ∧
         ∃ (ef : List Bool) (sveC : SveState), sveC.vlLen = ts.sve.vlLen ∧ sveC.pendingMovprfx = none ∧
           ms'_raw = mkMsRaw retTid ef sveP sveC)) := by
    cases hmt with
    | exec _ hts' _ _ hfet hnsvc _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet; exact absurd rfl hnsvc
    | exec_svc _ hts' _ _ _ _ hsvc =>
      rw [hts_ms] at hts'; cases hts'; exact (hsvc_iff ms'_raw).mp hsvc
    | exec_svc_movprfx _ hts' _ _ _ hmp =>
      rw [hts_ms] at hts'; cases hts'; rw [hmov_ts] at hmp; cases hmp
    | halt_unmapped _ hts' _ _ _ hfet =>
      rw [hts_ms] at hts'; cases hts'; rw [hfetch] at hfet; cases hfet
    | deliver_sig _ _ hts' _ _ _ hsig' _ =>
      rw [hts_ms] at hts'; cases hts'
      rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
    | exec_rt_sigreturn_trampoline _ _ hts' _ _ hdepth _ _ =>
      rw [hts_ms] at hts'; cases hts'
      have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_signal_wake _ _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_spurious_wake _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
    | futex_deadlock_stutter _ hts' _ hw _ _ =>
      rw [hts_ms] at hts'; cases hts'; rw [hawake] at hw; cases hw
  have htc_step :
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ P_tc) ⊢
        |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os ms'_raw) rem') ∗ Q_tc) :=
    sep_exists_elim_lU fun rem => hTc os ms.ms ms'_raw hmt tr rem
  rcases hex with ⟨sveP, _, hmpP, ⟨err, herr, rfl⟩ | ⟨retTid, hret_ne0, hret_nemain, hret_lt, hret_dead, ef, sveC, _, hmpC, rfl⟩⟩
  · -- Kernel allocation failure branch: `ms1 = ms.setThread tid (mkParentFail err sveP)`
    let parentTs := mkParentFail err sveP
    let ms1 := ms.setThread tid parentTs
    have hms1_ms : ms1.ms = ms.ms.setThread os parentTs := by
      unfold ms1 GhostMtState.setThread
      simp [hos]
    have hparent_rb : machineRegsOfThread parentTs = { rb with x0 := err } := by
      rw [← hrb]
      exact machineRegsOfThread_write_x0U ts err (ts.pc + 4#64) none
        ts.clearChildTid ts.status ts.futexWait sveP
    have hdit1 : ∀ ff : MtMachineFrag,
        MtDitRel ms (atTid tid (fragRegs rb) • ff) →
        MtDitRel ms1 (atTid tid (fragRegs { rb with x0 := err }) • ff) := by
      intro ff hdit t hne
      have hdit_eq : ((atTid tid (fragRegs { rb with x0 := err }) • ff).threads t).dit =
          ((atTid tid (fragRegs rb) • ff).threads t).dit := by
        by_cases ht : t = tid
        · subst ht; simp [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, ThreadCpuFrag.op_dit]
        · simp [MtMachineFrag.op_threads, atTid, ht, ThreadCpuFrag.op_dit]
      rw [hdit_eq] at hne ⊢
      obtain ⟨ts0, hts0, hd⟩ := hdit t hne
      by_cases ht : t = tid
      · subst ht; rw [hts] at hts0; cases hts0
        exact ⟨parentTs, by simp [ms1, GhostMtState.threads_setThread], hd⟩
      · exact ⟨ts0, by simp [ms1, GhostMtState.threads_setThread, ht, hts0], hd⟩
    have hupd_m := ownMtStateAuth_frag_update (Extra := Extra) (ms := ms) (ms' := ms1)
      (f := atTid tid (fragRegs rb))
      (f' := atTid tid (fragRegs { rb with x0 := err }))
      hva (mtSigStateInv_setThreadU (ts := ts) (ts' := parentTs) hsig hts rfl rfl)
      (fun ff _ _ hrel =>
        mtMachineRelProp_setThread_regsU (ts := ts) (ts' := parentTs) hts hparent_rb rfl rfl rfl rfl rfl ff hrel)
      (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial) hdit1
      (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
      (hmov' := fun hmov => mtMovprfxInv_setThread hmov hmpP)
      (hhw' := fun ff _ hhw => by
        refine mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms1)
          (f := atTid tid (fragRegs rb))
          (f' := atTid tid (fragRegs { rb with x0 := err }))
          (fun t => by dsimp only [atTid, toThreadCpu, fragRegs, fragRegsCore]; split <;> rfl)
          (fun t => by dsimp only [atTid, toThreadCpu]; split <;> rfl)
          rfl rfl rfl rfl (fun t ts0 ht0 => ?_) hhw
        rw [GhostMtState.threads_setThread] at ht0
        by_cases h : (t == tid) = true
        · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact Or.inl rfl
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact Or.inr ⟨ts0, ht0, rfl⟩)
    have hwf1 : MtStateWfU ms1 :=
      mtStateWfU_setThread hwf hts hrun hawake (fun hnem => hwf.2.2.2.2.1 tid ts hnem hts) (fun _ h => h)
    have hpool1 : blockedRegsPoolU (Extra := Extra) ms1 (ms1.nextTid - 1) =
        blockedRegsPoolU ms (ms.nextTid - 1) :=
      blockedRegsPoolU_setThread_awake hts hawake hawake
    have htn1 : threadNextU ms1 tid = .runnable (pc + 4#64) := by
      rw [threadNextU_eq]
      have hge1 : ms1.shared.groupExit = none := by
        simpa [ms1, GhostMtState.shared, GhostMtState.setThread, MtState.setThread] using hge
      have hts1 : ms1.threads tid = some parentTs := by
        simp [ms1, GhostMtState.threads_setThread]
      rw [hge1, hts1]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, parentTs, mkParentFail, hrun, hpc, hawake]
      rfl
    have hchild1 : (if ms1.nextTid > ms.nextTid then threadContU .tot childWp ms1 ms.nextTid ⊤ else iprop(emp)) =
        iprop(emp) := by
      have hnot : ¬ (ms1.nextTid > ms.nextTid) := Nat.lt_irrefl _
      simp [hnot]
    have hupd_em : ownExclMonAuth (Extra := Extra) ms ⊢ |==> ownExclMonAuth ms1 := by
      refine exclMon_step_ro rfl (Nat.le_refl _) fun t ts0 ht0 => ?_
      rw [GhostMtState.threads_setThread] at ht0
      by_cases h : (t == tid) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact Or.inl rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact Or.inr ⟨ts0, ht0, rfl⟩
    have hre_in :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               tpidrOwnAt tid dq tp ∗
               ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
               ownMtFrag (atTid tid (fragSigMask sm)) ∗
               spawnIn ∗
               P_tc ∗ childSpec ∗ parentCont) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗
                ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
                ownExclMonAuth ms ∗
                ownSpawnAuth (mtIsMultiThreaded ms) ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗
                tpidrOwnAt tid dq tp ∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗
                spawnIn ∗
                parentCont) := by
      unfold regsOwnAt
      have hdrop_l :
          iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
                ownMtFrag (atTid tid (fragRegs rb)) ∗
                tpidrOwnAt tid dq tp ∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗
                spawnIn ∗
                P_tc ∗ childSpec ∗ parentCont) ⊢
            iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ P_tc ∗
                  (tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                   ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗ parentCont)) := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right)))) |>.trans ?_
        -- bubble `P_tc` past 4 items to the front
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp))))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)))).trans ?_
        refine (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp))).trans ?_
        exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
      refine (Iris.BI.sep_mono hdrop_l .rfl).trans ?_
      exact sep_re_in_emU _ _ _ _ _ _ _ _
    refine hre_in.trans ?_
    refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono htc_step (Iris.BI.sep_mono hupd_em .rfl))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right)).trans ?_
    refine ((Iris.BI.sep_mono .rfl bupd_sepU).trans bupd_sepU).trans (Iris.BIUpdate.mono ?_)
    refine Iris.BI.exists_intro_trans ms1 ?_
    refine mtU_sep_pure_intro_l ⟨hms1_ms, ghostMtStepRel_setThread ms tid parentTs⟩ ?_
    rw [htn1, hchild1]
    have hsi1 :
        iprop(ownMtStateAuth (Extra := Extra) ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os parentTs)) rem') ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ⊢
          MtStateInterpStop prog stop ms1 (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os parentTs)) := by
      have hmt1 : mtIsMultiThreaded ms1 = mtIsMultiThreaded ms := rfl
      have hb1 : (if ms1.shared.groupExit.isNone then blockedRegsPoolU (Extra := Extra) ms1 (ms1.nextTid - 1)
          else iprop(emp)) = blockedRegsPoolU ms1 (ms1.nextTid - 1) := by
        simp [ms1, GhostMtState.shared, GhostMtState.setThread, MtState.setThread, hge]
      have hem1 : (if ms1.shared.groupExit.isNone then ownExclMonAuth (Extra := Extra) ms1
          else iprop(emp)) = ownExclMonAuth ms1 := by
        simp [ms1, GhostMtState.shared, GhostMtState.setThread, MtState.setThread, hge]
      rw [← hmt1, ← hpool1, ← hb1, ← hem1]
      exact mtStateInterpStop_intro hwf1 (Or.inl (by
        simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, ms1, GhostMtState.setThread, MtState.setThread, hge]))
    have hparent_done :
        iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
              tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗ parentCont) ⊢
          Post (.runnable (pc + 4#64)) := by
      have hpack :
          iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
                tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn) ⊢
            iprop(tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                  ownMtFrag (atTid tid (fragSigMask sm)) ∗ Q_tc ∗
                  ((∃ retTid' : Tid, ⌜2 ≤ retTid' ∧ retTid' < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                      regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid' }) ∨
                   (∃ err' : BitVec 64, ⌜err' = -Arm64.EAGAIN ∨ err' = -ENOMEM⌝ ∗
                      spawnIn ∗ regsOwnAt tid { rb with x0 := err' }))) := by
        have h1 :
            iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
                  tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                  ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn) ⊢
              iprop(tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                    ownMtFrag (atTid tid (fragSigMask sm)) ∗ Q_tc ∗
                    spawnIn ∗ regsOwnAt tid { rb with x0 := err }) := by
          unfold regsOwnAt
          calc iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
                     tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                     ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn)
              ⊢ iprop(Q_tc ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                      ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗
                      ownMtFrag (atTid tid (fragRegs { rb with x0 := err }))) := by
                refine Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
                refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
                refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
                refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl .rfl)
            _ ⊢ iprop(tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                      ownMtFrag (atTid tid (fragSigMask sm)) ∗ Q_tc ∗
                      spawnIn ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := err }))) := by
                refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
                |>.trans (Iris.BI.sep_mono .rfl ?_)
                refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
                |>.trans (Iris.BI.sep_mono .rfl ?_)
                exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
        refine h1.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl ?_))))
        exact (Iris.BI.exists_intro_trans err (mtU_sep_pure_intro_l herr .rfl)).trans Iris.BI.or_intro_r
      have hpull_pc :
          iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
                tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗ parentCont) ⊢
            iprop(parentCont ∗
                  (ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
                   tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                   ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn)) := by
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl sep_swU)))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_swU))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_swU)).trans ?_
        exact (Iris.BI.sep_mono .rfl sep_swU).trans sep_swU
      exact (hpull_pc.trans (Iris.BI.sep_mono .rfl hpack)).trans (Iris.BI.wand_elim .rfl)
    have hre_out :
        iprop((ownMtStateAuth (Extra := Extra) ms1 ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := err }))) ∗
              ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os parentTs)) rem') ∗ Q_tc) ∗
              ownExclMonAuth ms1 ∗
              ownSpawnAuth (mtIsMultiThreaded ms) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗
              tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗ parentCont) ⊢
          iprop((ownMtStateAuth ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                 (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.setThread os parentTs)) rem') ∗
                 blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
                (ownMtFrag (atTid tid (fragRegs { rb with x0 := err })) ∗ Q_tc ∗
                 tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗ parentCont)) := by
      exact sep_re_out_emU _ _ _ _ _ _ _ _
    refine hre_out.trans (Iris.BI.sep_mono hsi1 ?_)
    refine hparent_done.trans ?_
    refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl ?_)
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono wokenRegsPoolU_setThread .rfl)
  · -- Successful spawn branch: existential OS TID `retTid`, fresh logical TID `childTid = ms.nextTid`
    have hret_ge2 : 2 ≤ retTid := by
      cases retTid with
      | zero => exact absurd rfl hret_ne0
      | succ n =>
        cases n with
        | zero => exact absurd rfl hret_nemain
        | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    let parentTs := mkParent retTid sveP
    let ms1 := ms.spawnChild tid parentTs retTid (mkChild ef sveC) ms.shared.mem false
    have hms1_ms : ms1.ms = mkMsRaw retTid ef sveP sveC := by
      unfold ms1 mkMsRaw GhostMtState.spawnChild
      simp [hos, parentTs]
    have hms1_threads : ∀ t, ms1.threads t =
        if t == childTid then some (mkChild ef sveC)
        else if t == tid then some parentTs
        else ms.threads t := by
      intro t
      unfold ms1 GhostMtState.threads GhostMtState.spawnChild
      change (if t == childTid then some (retTid, mkChild ef sveC)
        else if t == tid then some ((ms.osTid tid).getD tid, parentTs)
        else ms.lthreads t).map Prod.snd = _
      by_cases h1 : (t == childTid) = true
      · simp [h1]
      · by_cases h2 : (t == tid) = true
        · simp [h1, h2]
        · simp [h1, h2]
    let childFrags : MtMachineFrag :=
      atTid childTid (fragRegs childRb) •
      (atTid childTid (fragTpidr .discard childTp) •
       (atTid childTid (fragSigAltStack {}) •
        (atTid childTid (fragSigMask sm) •
         atTid childTid (fragSigPending 0#64))))
    have hparent_rb : machineRegsOfThread parentTs = { rb with x0 := BitVec.ofNat 64 retTid } := by
      rw [← hrb]
      exact machineRegsOfThread_write_x0U ts (BitVec.ofNat 64 retTid) (ts.pc + 4#64) none
        ts.clearChildTid ts.status ts.futexWait sveP
    have hchild_rb : machineRegsOfThread (mkChild ef sveC) = childRb := by
      have h1 := machineRegsOfThread_write_x0_spU ts 0#64 (if rb.x1 == 0#64 then ts.sp else rb.x1)
        (ts.pc + 4#64) (if setTls then rb.x3 else ts.tpidrEl0) ef sveC none .Running {} 0#64 none none
      have heq : machineRegsOfThread (mkChild ef sveC) =
          machineRegsOfThread { ts with
            regs := ts.regs.write 0#5 0#64
            sp := if rb.x1 == 0#64 then ts.sp else rb.x1
            pc := ts.pc + 4#64
            tpidrEl0 := if setTls then rb.x3 else ts.tpidrEl0
            exclFails := ef
            sve := sveC
            exclMon := none
            status := .Running
            sigAltStack := {}
            sigPending := 0#64
            clearChildTid := none
            futexWait := none } := rfl
      rw [heq]; simpa [childRb, hrb, hsp_eq] using h1
    have hchild_tp : (mkChild ef sveC).tpidrEl0 = childTp := by
      simp [mkChild, childTp, setTls, htp_eq]
    have hsig1 : MtSigStateInv ms1 := by
      refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
      rw [hms1_threads t] at ht0
      by_cases hc : (t == childTid) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; simp [mkChild]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ht0
        by_cases hp : (t == tid) = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hsig.2 tid ts hts
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0; exact hsig.2 t ts0 ht0
    have hdisc_new : MtTpidrDiscardOnly (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) := by
      refine mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial) ?_
      refine mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial) ?_
      refine mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr rfl) ?_
      refine mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial) ?_
      refine mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial)
        ((mtTpidrDiscardOnly_atTid_iff childTid _).mpr trivial)
    have hdit1 : ∀ ff : MtMachineFrag,
        MtDitRel ms (atTid tid (fragRegs rb) • ff) →
        MtDitRel ms1 ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff) := by
      intro ff hdit t hne
      have hdit_eq : (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t).dit =
          ((atTid tid (fragRegs rb) • ff).threads t).dit := by
        by_cases h2 : t = childTid
        · subst h2
          simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
            beq_eq_false_iff_ne.mpr hchild_ne, Bool.false_eq_true,
            ThreadCpuFrag.op_dit, toThreadCpu, fragRegs, fragTpidr,
            fragSigAltStack, fragSigMask, fragSigPending]
          cases (ff.threads childTid).dit <;> rfl
        · by_cases ht : t = tid
          · subst ht
            simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
              beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true,
              ThreadCpuFrag.op_dit, toThreadCpu, fragRegs]
            cases (ff.threads t).dit <;> rfl
          · simp only [childFrags, MtMachineFrag.op_threads, atTid,
              beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
              ThreadCpuFrag.op_dit]
            cases (ff.threads t).dit <;> rfl
      rw [hdit_eq] at hne ⊢
      obtain ⟨ts0, hts0, hd⟩ := hdit t hne
      by_cases hc : t = childTid
      · subst hc; rw [hchild_none] at hts0; cases hts0
      · by_cases hp : t = tid
        · subst hp; rw [hts] at hts0; cases hts0
          exact ⟨parentTs, by rw [hms1_threads t]; simp [hc], hd⟩
        · exact ⟨ts0, by rw [hms1_threads t]; simp [hc, hp, hts0], hd⟩
    have hupd_m := ownMtStateAuth_frag_update_rel (Extra := Extra) (ms := ms) (ms' := ms1)
      (f := atTid tid (fragRegs rb))
      (f' := atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags)
      hva hsig1 (fun ff _ _ ⟨hT, hSh, hL, hIc, hzva, hcl⟩ => by
        have htid_regs_eq : ((atTid tid (fragRegs rb) • ff).threads tid).regs =
            some (Iris.Excl.excl (DiscreteVal.mk rb)) • (ff.threads tid).regs := by
          simp [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore]
        have htid_ne : (atTid tid (fragRegs rb) • ff).threads tid ≠ {} := by
          intro h0; have hr := congrArg ThreadCpuFrag.regs h0; rw [htid_regs_eq] at hr
          cases hfr : (ff.threads tid).regs <;> simp [hfr, ORA.op, optionOp] at hr
        obtain ⟨ts0, hts0, htr0⟩ := hT tid htid_ne
        rw [hts] at hts0; cases hts0
        have hfr_none : (ff.threads tid).regs = none :=
          (exclOptRel_op_some_frame_none (htid_regs_eq ▸ htr0.1)).1
        have hfc_empty : ff.threads childTid = {} := by
          by_cases h0 : ff.threads childTid = {}
          · exact h0
          · exfalso
            have hceq : (atTid tid (fragRegs rb) • ff).threads childTid = ff.threads childTid := by
              simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne hchild_ne,
                Bool.false_eq_true, ↓reduceIte]
              exact UORA.unit_left_id
            obtain ⟨_, hts_c, _⟩ := hT childTid (hceq.symm ▸ h0)
            rw [hchild_none] at hts_c; cases hts_c
        have hcf_linux : childFrags.linux = {} := by
          simp [childFrags, atTid, toLinuxShared, toLinux, toLinuxCore, fragRegs, fragRegsCore, fragTpidr,
            fragSigAltStack, fragSigMask, fragSigPending]
        have hl_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).linux =
            (atTid tid (fragRegs rb) • ff).linux := by
          simp only [MtMachineFrag.op_linux, hcf_linux]
          have h1 : (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).linux = {} := rfl
          have h2 : (atTid tid (fragRegs rb)).linux = {} := rfl
          rw [h1, h2]
          change Iris.ORA.op (Iris.ORA.op (UORA.unit : LinuxMemFrag) UORA.unit) ff.linux =
            Iris.ORA.op (UORA.unit : LinuxMemFrag) ff.linux
          rw [UORA.unit_left_id]
        have hrx : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).rxStage =
            (atTid tid (fragRegs rb) • ff).rxStage := by
          funext a
          simp only [childFrags, MtMachineFrag.op_rxStage, atTid, fragRegs, fragRegsCore,
            fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]
          cases ff.rxStage a <;> rfl
        have hzva_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).zvaGranule =
            (atTid tid (fragRegs rb) • ff).zvaGranule := rfl
        have hcl_eq : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).cacheLine =
            (atTid tid (fragRegs rb) • ff).cacheLine := rfl
        refine ⟨fun t hne => ?_, hl_eq ▸ hSh, ?_, ?_, hzva_eq ▸ hzva, hcl_eq ▸ hcl⟩
        · by_cases htc : t = childTid
          · rw [htc]
            refine ⟨mkChild ef sveC, by rw [hms1_threads childTid]; simp, ?_⟩
            have hth_c : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads childTid =
                childFrags.threads childTid := by
              simp only [MtMachineFrag.op_threads, hfc_empty]
              have hp0 : (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads childTid = {} := by
                simp [atTid, hchild_ne]
              rw [hp0]
              change Iris.ORA.op (Iris.ORA.op (UORA.unit : ThreadCpuFrag) (childFrags.threads childTid)) UORA.unit =
                childFrags.threads childTid
              rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id]
            rw [hth_c]
            have hth_val : childFrags.threads childTid = {
              regs := some (.excl ⟨childRb⟩)
              tpidr := some (.discard, Iris.toAgree ⟨childTp⟩)
              exclBound := ⟨none⟩
              sigAltStack := some (.excl ⟨{}⟩)
              sigMask := some (.excl ⟨sm⟩)
              sigPending := some (.excl ⟨0#64⟩)
              exclMon := some (.excl ⟨none⟩)
              exclMonAddr := some (.excl ⟨none⟩) } := by
              apply ThreadCpuFrag.ext <;>
                (simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
                  ThreadCpuFrag.op_regs, ThreadCpuFrag.op_tpidr, ThreadCpuFrag.op_exclBound,
                  ThreadCpuFrag.op_sigAltStack, ThreadCpuFrag.op_sigMask, ThreadCpuFrag.op_sigPending,
                  ThreadCpuFrag.op_dit, ThreadCpuFrag.op_exclMon, ThreadCpuFrag.op_exclMonAddr,
                  ThreadCpuFrag.op_concExclMonAddr,
                  toThreadCpu, fragRegs, fragRegsCore,
                  fragTpidr, fragSigAltStack, fragSigMask, fragSigPending]; rfl)
            rw [hth_val]
            exact ⟨hchild_rb, ⟨Iris.DFrac.valid_discard, by rw [hchild_tp]⟩,
              (by intro _ hk; cases hk), rfl, hsm_eq, rfl, trivial, trivial, trivial, trivial⟩
          · have hcf_t : childFrags.threads t = {} := by
              simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_false_of_ne htc,
                Bool.false_eq_true, ↓reduceIte]
              change Iris.ORA.op (UORA.unit : ThreadCpuFrag)
                (Iris.ORA.op UORA.unit (Iris.ORA.op UORA.unit (Iris.ORA.op UORA.unit UORA.unit))) = {}
              repeat rw [UORA.unit_left_id]
              rfl
            by_cases htp_t : t = tid
            · subst htp_t
              refine ⟨parentTs, by rw [hms1_threads t]; simp [htc], ?_⟩
              have hth_p : ((atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t =
                  (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads t • ff.threads t := by
                simp only [MtMachineFrag.op_threads, hcf_t]
                have hru : (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads t • ({} : ThreadCpuFrag) =
                    (atTid t (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })).threads t :=
                  ORA.comm.trans UORA.unit_left_id
                rw [hru]
              rw [hth_p]
              refine ⟨?_,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, fragRegs, fragRegsCore] using htr0.2.2.2.2.2.2.2.2.2⟩
              simp only [atTid, BEq.rfl, ↓reduceIte,
                ThreadCpuFrag.op_regs, toThreadCpu, fragRegs, fragRegsCore, hfr_none]
              exact hparent_rb
            · have heq1 : ((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t =
                  ff.threads t := by
                simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne htp_t,
                  Bool.false_eq_true, ↓reduceIte, hcf_t]
                change Iris.ORA.op (Iris.ORA.op (UORA.unit : ThreadCpuFrag) UORA.unit) (ff.threads t) =
                  ff.threads t
                rw [UORA.unit_left_id, UORA.unit_left_id]
              have heq2 : (atTid tid (fragRegs rb) • ff).threads t = ff.threads t := by
                simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne htp_t,
                  Bool.false_eq_true, ↓reduceIte]
                exact UORA.unit_left_id
              rw [heq1] at hne ⊢
              rw [← heq2] at hne
              obtain ⟨ts1, hts1, hcpu1⟩ := hT t hne
              rw [heq2] at hcpu1
              exact ⟨ts1, by rw [hms1_threads t]; simp [htc, htp_t, hts1], hcpu1⟩
        · rw [hl_eq]
          exact (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms1.toLinuxOsState)
            rfl rfl rfl rfl rfl rfl hSh).mp hL
        · exact ⟨fun a ag h => hIc.1 a ag (by rw [← hl_eq]; exact h),
            fun a r h => hIc.2 a r (by rw [← hrx]; exact h)⟩)
      (fun _ => hdisc_new) hdit1
      (fun _ t => by
        by_cases htc : t = childTid
        · subst htc
          simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
            beq_eq_false_iff_ne.mpr hchild_ne, Bool.false_eq_true,
            ThreadCpuFrag.op_exclMon, toThreadCpu, fragRegs, fragRegsCore, fragTpidr,
            fragSigAltStack, fragSigMask, fragSigPending]
          trivial
        · by_cases htp_t : t = tid
          · subst htp_t
            simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
              beq_eq_false_iff_ne.mpr htc, Bool.false_eq_true,
              ThreadCpuFrag.op_exclMon, toThreadCpu, fragRegs, fragRegsCore, fragTpidr,
              fragSigAltStack, fragSigMask, fragSigPending]
            trivial
          · simp only [childFrags, MtMachineFrag.op_threads, atTid,
              beq_eq_false_iff_ne.mpr htc, beq_eq_false_iff_ne.mpr htp_t, Bool.false_eq_true, ↓reduceIte,
              ThreadCpuFrag.op_exclMon]
            trivial)
      (hfpcr' := fun hfpcr t ts0 ht0 => by
        rw [hms1_threads t] at ht0
        by_cases hc : (t == childTid) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hfpcr tid ts hts
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ht0
          by_cases hp : (t == tid) = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hfpcr tid ts hts
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0; exact hfpcr t ts0 ht0)
      (hmov' := fun hmov t ts0 ht0 => by
        rw [hms1_threads t] at ht0
        by_cases hc : (t == childTid) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hmpC
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ht0
          by_cases hp : (t == tid) = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hmpP
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0; exact hmov t ts0 ht0)
      (hhw' := fun ff hmr hv hhw => by
        have hconc_eq : ∀ t, (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t).concExclMonAddr =
            ((atTid tid (fragRegs rb) • ff).threads t).concExclMonAddr := fun t => by
          by_cases htc : t = childTid
          · subst htc
            simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
              beq_eq_false_iff_ne.mpr hchild_ne, Bool.false_eq_true,
              ThreadCpuFrag.op_concExclMonAddr, toThreadCpu]
            rfl
          · by_cases htp_t : t = tid
            · subst htp_t
              simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
                beq_eq_false_iff_ne.mpr htc, Bool.false_eq_true,
                ThreadCpuFrag.op_concExclMonAddr, toThreadCpu]
              rfl
            · simp only [childFrags, MtMachineFrag.op_threads, atTid,
                beq_eq_false_iff_ne.mpr htc, beq_eq_false_iff_ne.mpr htp_t, Bool.false_eq_true, ↓reduceIte,
                ThreadCpuFrag.op_concExclMonAddr]
              rfl
        refine ⟨⟨mtExclMonAddrUnknownOnly_op_of_valid ?_ (mtExclMonAddrUnknownOnly_mono_right hhw.1.1) hv,
          fun t ts0 ht0 => ?_,
          fun t => by rw [hconc_eq t]; exact hhw.1.2.2.1 t,
          fun t => ?_⟩,
          fun ag hag => hhw.2.1 ag hag, fun ag hag => hhw.2.2.1 ag hag,
          fun ag hag => hhw.2.2.2 ag hag⟩
        · intro t
          by_cases htc : t = childTid
          · subst htc
            simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
              beq_eq_false_iff_ne.mpr hchild_ne, Bool.false_eq_true,
              ThreadCpuFrag.op_exclMonAddr, toThreadCpu, fragRegs, fragRegsCore, fragTpidr,
              fragSigAltStack, fragSigMask, fragSigPending]
            trivial
          · by_cases htp_t : t = tid
            · subst htp_t
              simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
                beq_eq_false_iff_ne.mpr htc, Bool.false_eq_true,
                ThreadCpuFrag.op_exclMonAddr, toThreadCpu, fragRegs, fragRegsCore, fragTpidr,
                fragSigAltStack, fragSigMask, fragSigPending]
              trivial
            · simp only [childFrags, MtMachineFrag.op_threads, atTid,
                beq_eq_false_iff_ne.mpr htc, beq_eq_false_iff_ne.mpr htp_t, Bool.false_eq_true, ↓reduceIte,
                ThreadCpuFrag.op_exclMonAddr]
              trivial
        · rw [hconc_eq t]
          rw [hms1_threads t] at ht0
          by_cases hc : (t == childTid) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at ht0; subst ht0
            exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ht0
            by_cases hp : (t == tid) = true
            · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0; subst ht0
              exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0
              exact hhw.1.2.1 t ts0 ht0
        · rw [hconc_eq t]
          by_cases htc : t = childTid
          · subst htc
            have hfc_empty : ff.threads childTid = {} := by
              by_cases h0 : ff.threads childTid = {}
              · exact h0
              · exfalso
                have hceq : (atTid tid (fragRegs rb) • ff).threads childTid = ff.threads childTid := by
                  simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne hchild_ne,
                    Bool.false_eq_true, ↓reduceIte]
                  exact UORA.unit_left_id
                obtain ⟨_, hts_c, _⟩ := hmr.1 childTid (hceq.symm ▸ h0)
                rw [hchild_none] at hts_c; cases hts_c
            have hconc_none : ((atTid tid (fragRegs rb) • ff).threads childTid).concExclMonAddr = none := by
              simp only [MtMachineFrag.op_threads, atTid, beq_false_of_ne hchild_ne,
                Bool.false_eq_true, ↓reduceIte, hfc_empty]
              rfl
            rw [hconc_none]
            intro ⟨_, h2⟩; cases h2
          · have hexcl_eq : (((atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }) • childFrags) • ff).threads t).exclMonAddr =
                ((atTid tid (fragRegs rb) • ff).threads t).exclMonAddr := by
              by_cases htp_t : t = tid
              · subst htp_t
                simp only [childFrags, MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte,
                  beq_eq_false_iff_ne.mpr htc, Bool.false_eq_true,
                  ThreadCpuFrag.op_exclMonAddr, toThreadCpu, fragRegs, fragRegsCore]
                rfl
              · simp only [childFrags, MtMachineFrag.op_threads, atTid,
                  beq_eq_false_iff_ne.mpr htc, beq_eq_false_iff_ne.mpr htp_t, Bool.false_eq_true, ↓reduceIte,
                  ThreadCpuFrag.op_exclMonAddr]
                rfl
            rw [hexcl_eq]
            exact hhw.1.2.2.2 t)
    have hmt1 : mtIsMultiThreaded ms1 = true := by
      unfold mtIsMultiThreaded
      have : ms1.nextTid > mainTid + 1 :=
        Nat.lt_of_le_of_lt hchild_ge2 (Nat.lt_succ_self childTid)
      exact decide_eq_true this
    have hupd_sp :
        iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ spawnIn) ⊢
          |==> iprop(ownSpawnAuth (mtIsMultiThreaded ms1) ∗ multiThreaded ∗ multiThreaded) := by
      rw [hmt1]
      exact hspawn_upd ms hwf
    have hwf1 : MtStateWfU ms1 := by
      have hne0 : tid ≠ 0 := by intro h0; subst h0; rw [hwf.2.1] at hts; cases hts
      have hcne0 : (0 : Tid) ≠ childTid :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hchild_ge2)
      refine ⟨Nat.le_trans hchild_ge2 (Nat.le_succ childTid),
        by rw [hms1_threads 0]; simp [hcne0, hne0.symm, hwf.2.1], fun t ht => ?_,
        fun t ts0 ht0 hne_r => ?_, fun t ts0 hnem ht0 => ?_, hwf.2.2.2.2.2.1, fun hge1 => ?_,
        GhostMtState.coupled_spawnChild (mtStateWfU_coupled hwf) hwf.1
          (fun t ht => (GhostMtState.threads_eq_none_iff ms t).mp (hwf.2.2.1 t ht))
          hl hrun hret_ne0 hret_nemain hret_lt hret_dead hrun rfl,
        fun t ts0 ht0 => ?_,
        by change ms.shared.sharedSigPending = 0#64; exact mtStateWfU_sharedSigPending hwf,
        by change ms.shared.monoNs = none; exact mtStateWfU_monoNs hwf⟩
      · have ht_ge_succ : childTid + 1 ≤ t := by simpa [ms1, GhostMtState.spawnChild] using ht
        have ht_ge : ms.nextTid ≤ t := Nat.le_trans (Nat.le_succ _) ht_ge_succ
        have hnec : t ≠ childTid :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self childTid) ht_ge_succ)
        have hnet : t ≠ tid := by
          intro heq; subst heq
          have := hwf.2.2.1 t ht_ge
          rw [this] at hts; cases hts
        rw [hms1_threads t]; simp [hnec, hnet, hwf.2.2.1 t ht_ge]
      · rw [hms1_threads t] at ht0
        by_cases h2 : (t == childTid) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ht0
          by_cases hp : (t == tid) = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact hawake
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0; exact hwf.2.2.2.1 t ts0 ht0 hne_r
      · rw [hms1_threads t] at ht0
        by_cases h2 : (t == childTid) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ht0
          by_cases hp : (t == tid) = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0
            have hteq : t = tid := beq_iff_eq.mp hp
            subst ht0; subst hteq; exact hwf.2.2.2.2.1 t ts hnem hts
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0; exact hwf.2.2.2.2.1 t ts0 hnem ht0
      · obtain ⟨tsm, htsm, hrunm⟩ := hwf.2.2.2.2.2.2.1 hge1
        have hm_ne_c : mainTid ≠ childTid :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild_ge2)
        by_cases htm : tid = mainTid
        · subst htm
          refine ⟨parentTs, by rw [hms1_threads mainTid]; simp [hm_ne_c], ?_⟩
          rw [hts] at htsm; cases htsm; exact hrunm
        · refine ⟨tsm, ?_, hrunm⟩
          have hm1 : (mainTid == childTid) = false := beq_eq_false_iff_ne.mpr hm_ne_c
          have hm2 : (mainTid == tid) = false := beq_eq_false_iff_ne.mpr (Ne.symm htm)
          rw [hms1_threads mainTid]; simp [hm1, hm2, htsm]
      · rw [hms1_threads t] at ht0
        by_cases h2 : (t == childTid) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ht0
          by_cases hp : (t == tid) = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at ht0; subst ht0
            change ts.sigTrampolineDepth = 0
            exact mtStateWfU_sigTrampolineDepth hwf hts
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht0
            exact mtStateWfU_sigTrampolineDepth hwf ht0
    have hpool1 :
        blockedRegsPoolU (Extra := Extra) ms (ms.nextTid - 1) ⊢
          blockedRegsPoolU ms1 (ms1.nextTid - 1) := by
      let k := ms.nextTid - 1
      have hchild_ge1 : 1 ≤ childTid := Nat.le_trans (by decide : 1 ≤ 2) hchild_ge2
      have hk1 : k + 1 = childTid := Nat.sub_add_cancel hchild_ge1
      have hms1_sub : ms1.nextTid - 1 = k + 1 :=
        (Nat.add_sub_cancel childTid 1).trans hk1.symm
      rw [hms1_sub]
      change blockedRegsPoolU ms k ⊢ iprop(blockedRegsPoolU ms1 k ∗ blockedRegOfThreadU ms1 (k + 1))
      have hblk_last : blockedRegOfThreadU (Extra := Extra) ms1 (k + 1) = iprop(emp) := by
        rw [hk1]
        unfold blockedRegOfThreadU
        rw [hms1_threads childTid]
        simp [mkChild]
      have hblk_eq : blockedRegsPoolU (Extra := Extra) ms k = blockedRegsPoolU ms1 k := by
        refine blockedRegsPoolU_congr fun t _ htle => ?_
        have ht_lt : t < childTid := hk1 ▸ Nat.lt_succ_of_le htle
        have ht_nec : t ≠ childTid := Nat.ne_of_lt ht_lt
        unfold blockedRegOfThreadU
        rw [hms1_threads t]
        by_cases hp : t = tid
        · subst hp; simp [parentTs, mkParent, ht_nec, hts, hawake]
        · simp [ht_nec, hp]
      rw [hblk_last, ← hblk_eq]
      exact Iris.BI.sep_emp.mpr
    have hwoken1 : (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms ms1 tid (ms.nextTid - 1) := by
      refine wokenRegsPoolU_trivial fun t _ htle hne => ?_
      have hchild_ge1 : 1 ≤ childTid := Nat.le_trans (by decide : 1 ≤ 2) hchild_ge2
      have ht_lt : t < childTid := Nat.sub_add_cancel hchild_ge1 ▸ Nat.lt_succ_of_le htle
      have ht_nec : t ≠ childTid := Nat.ne_of_lt ht_lt
      unfold wokenRegOfThreadU
      rw [hms1_threads t]
      simp only [hne, beq_false_of_ne hne, beq_false_of_ne ht_nec,
        Bool.false_eq_true, ↓reduceIte]
      cases ms.threads t with
      | none => rfl
      | some ts0 => cases hfw : ts0.futexWait <;> simp [hfw]
    have htn_p : threadNextU ms1 tid = .runnable (pc + 4#64) := by
      have hne2 : (tid == childTid) = false := beq_eq_false_iff_ne.mpr hchild_ne.symm
      unfold threadNextU
      rw [hms1_threads tid]
      simp [ms1, GhostMtState.spawnChild, parentTs, mkParent, hne2, hge, hrun, hpc, hawake]
      rfl
    have htn_c : threadNextU ms1 childTid = .runnable (pc + 4#64) := by
      unfold threadNextU
      rw [hms1_threads childTid]
      simp [ms1, GhostMtState.spawnChild, mkChild, hge, hpc]
      rfl
    have hchild_if :
        (if ms1.nextTid > ms.nextTid then threadContU .tot childWp ms1 ms.nextTid ⊤ else iprop(emp)) =
          childWp childTid ⊤ (pc + 4#64) := by
      have hgt : ms1.nextTid > ms.nextTid := Nat.lt_succ_self ms.nextTid
      split
      · change threadContU .tot childWp ms1 childTid ⊤ = childWp childTid ⊤ (pc + 4#64)
        rw [threadContU, htn_c]; rfl
      · contradiction
    have hupd_em : ownExclMonAuth (Extra := Extra) ms ⊢
        |==> iprop(ownExclMonAuth ms1 ∗ exclMonAt childTid none) := by
      refine exclMon_step_clone rfl rfl fun t ts0 ht0 => ?_
      rw [hms1_threads t] at ht0
      by_cases h1 : (t == childTid) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact Or.inl rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ht0
        by_cases h2 : (t == tid) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at ht0; subst ht0; exact Or.inl rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ht0; exact Or.inr ⟨ts0, ht0, rfl⟩
    have hre_in :
        iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
               regsOwnAt tid rb ∗
               tpidrOwnAt tid dq tp ∗
               ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
               ownMtFrag (atTid tid (fragSigMask sm)) ∗
               spawnIn ∗
               P_tc ∗ childSpec ∗ parentCont) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
          iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) ∗
                (ownSpawnAuth (mtIsMultiThreaded ms) ∗ spawnIn) ∗
                ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ P_tc) ∗
                ownExclMonAuth ms ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗
                tpidrOwnAt tid dq tp ∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗
                childSpec ∗ parentCont) := by
      unfold regsOwnAt
      refine (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans ?_
      have hL :
          iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ tpidrOwnAt tid dq tp ∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗
                spawnIn ∗ P_tc ∗ childSpec ∗ parentCont) ⊢
            iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ spawnIn ∗ P_tc ∗
                  (tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                   ownMtFrag (atTid tid (fragSigMask sm)) ∗ childSpec ∗ parentCont)) := by
        refine Iris.BI.sep_mono .rfl ?_
        calc iprop(tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                   ownMtFrag (atTid tid (fragSigMask sm)) ∗ spawnIn ∗
                   P_tc ∗ childSpec ∗ parentCont)
            ⊢ iprop(spawnIn ∗ tpidrOwnAt tid dq tp ∗
                    ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                    ownMtFrag (atTid tid (fragSigMask sm)) ∗ P_tc ∗ childSpec ∗ parentCont) :=
              (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_swU)).trans
                ((Iris.BI.sep_mono .rfl sep_swU).trans sep_swU)
          _ ⊢ iprop(spawnIn ∗ P_tc ∗ tpidrOwnAt tid dq tp ∗
                    ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                    ownMtFrag (atTid tid (fragSigMask sm)) ∗ childSpec ∗ parentCont) :=
              Iris.BI.sep_mono .rfl
                ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_swU)).trans
                  ((Iris.BI.sep_mono .rfl sep_swU).trans sep_swU))
      refine (Iris.BI.sep_mono hL .rfl).trans ?_
      have hzip : ∀ R S P Rest A SA T Pool EM : MtIPropFor Extra,
          iprop((R ∗ S ∗ P ∗ Rest) ∗ (A ∗ SA ∗ T ∗ Pool ∗ EM)) ⊢
            iprop((A ∗ R) ∗ (SA ∗ S) ∗ (T ∗ P) ∗ EM ∗ Pool ∗ Rest) := fun _ _ _ _ _ _ _ _ _ => by
        have hzip2 : ∀ X1 Y1 X2 Y2 : MtIPropFor Extra,
            iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) ⊢ iprop((X2 ∗ X1) ∗ (Y1 ∗ Y2)) := fun _ _ _ _ =>
          sep_pull2U.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
        refine (hzip2 _ _ _ _).trans (Iris.BI.sep_mono .rfl ?_)
        refine (hzip2 _ _ _ _).trans (Iris.BI.sep_mono .rfl ?_)
        refine (hzip2 _ _ _ _).trans (Iris.BI.sep_mono .rfl ?_)
        exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans sep_swU)
      exact hzip _ _ _ _ _ _ _ _ _
    refine hre_in.trans ?_
    refine (Iris.BI.sep_mono hupd_m (Iris.BI.sep_mono hupd_sp
      (Iris.BI.sep_mono htc_step (Iris.BI.sep_mono hupd_em .rfl)))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl bupd_sepU)).trans ?_
    refine ((Iris.BI.sep_mono .rfl bupd_sepU).trans bupd_sepU).trans (Iris.BIUpdate.mono ?_)
    refine Iris.BI.exists_intro_trans ms1 ?_
    refine mtU_sep_pure_intro_l ⟨hms1_ms, ghostMtStepRel_spawnChild ms tid parentTs retTid (mkChild ef sveC) ms.shared.mem false⟩ ?_
    rw [htn_p, hchild_if]
    have hsi1 :
        iprop(ownMtStateAuth (Extra := Extra) ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms1) ∗
              (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (mkMsRaw retTid ef sveP sveC)) rem') ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ⊢
          MtStateInterpStop prog stop ms1 (tr ++ mtStepEffects prog ms.ms os (mkMsRaw retTid ef sveP sveC)) := by
      have hb1 : (if ms1.shared.groupExit.isNone then blockedRegsPoolU (Extra := Extra) ms1 (ms1.nextTid - 1)
          else iprop(emp)) = blockedRegsPoolU ms1 (ms1.nextTid - 1) := by
        simp [ms1, GhostMtState.spawnChild, hge]
      have hem1 : (if ms1.shared.groupExit.isNone then ownExclMonAuth (Extra := Extra) ms1
          else iprop(emp)) = ownExclMonAuth ms1 := by
        simp [ms1, GhostMtState.spawnChild, hge]
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpool1 .rfl)))).trans ?_
      rw [← hb1, ← hem1]
      exact mtStateInterpStop_intro hwf1 (Or.inl (by
        simp [GhostMtState.procStatus, MtState.procStatus, ms1, GhostMtState.spawnChild, hge]))
    have hchild_done :
        iprop(multiThreaded ∗ ownMtFrag childFrags ∗ exclMonAt childTid none ∗ childSpec) ⊢
          childWp childTid ⊤ (pc + 4#64) := by
      have hcf_split : iprop(ownMtFrag (Extra := Extra) childFrags ∗ exclMonAt childTid none) ⊢
          iprop(regsOwnAt childTid childRb ∗ tpidrOwnAt childTid .discard childTp ∗
                ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
                exclMonAt childTid none) := by
        unfold childFrags regsOwnAt tpidrOwnAt
        rw [ownMtFrag_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        exact Iris.BI.sep_assoc.mp
      have hcs_inst : childSpec ⊢
          iprop((multiThreaded ∗
                 regsOwnAt childTid childRb ∗
                 tpidrOwnAt childTid .discard childTp ∗
                 ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
                 ownMtFrag (atTid childTid (fragSigMask sm)) ∗
                 ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
                 exclMonAt childTid none) -∗ childWp childTid ⊤ (pc + 4#64)) := by
        refine (Iris.BI.forall_elim childTid).trans ?_
        exact Iris.BI.sep_emp.mpr.trans
          ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hchild_ne, hpred⟩)).trans (Iris.BI.wand_elim .rfl))
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hcf_split hcs_inst))).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl)
    have hparent_done :
        iprop(multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ Q_tc ∗
              tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗ parentCont) ⊢
          Post (.runnable (pc + 4#64)) := by
      have hpack :
          iprop(multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ Q_tc ∗
                tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm))) ⊢
            iprop(tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                  ownMtFrag (atTid tid (fragSigMask sm)) ∗ Q_tc ∗
                  ((∃ r : Tid, ⌜2 ≤ r ∧ r < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                      regsOwnAt tid { rb with x0 := BitVec.ofNat 64 r }) ∨
                   (∃ err' : BitVec 64, ⌜err' = -Arm64.EAGAIN ∨ err' = -ENOMEM⌝ ∗
                      spawnIn ∗ regsOwnAt tid { rb with x0 := err' }))) := by
        unfold regsOwnAt
        have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
          Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
        calc iprop(multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ Q_tc ∗
                   tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                   ownMtFrag (atTid tid (fragSigMask sm)))
            ⊢ iprop((multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid }))) ∗
                    (Q_tc ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                     ownMtFrag (atTid tid (fragSigMask sm)))) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((Q_tc ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                     ownMtFrag (atTid tid (fragSigMask sm))) ∗
                    (multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })))) :=
                Iris.BI.sep_comm.mp
          _ ⊢ iprop(Q_tc ∗ tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                    ownMtFrag (atTid tid (fragSigMask sm)) ∗
                    (multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })))) := by
                refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
                refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
                exact Iris.BI.sep_assoc.mp
          _ ⊢ iprop(tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                    ownMtFrag (atTid tid (fragSigMask sm)) ∗ Q_tc ∗
                    (multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })))) :=
                (hsw _ _ _).trans (Iris.BI.sep_mono .rfl ((hsw _ _ _).trans (Iris.BI.sep_mono .rfl (hsw _ _ _))))
          _ ⊢ _ :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                  (Iris.BI.sep_mono .rfl
                    ((Iris.BI.exists_intro_trans retTid
                      (mtU_sep_pure_intro_l ⟨hret_ge2, hret_lt⟩ .rfl)).trans Iris.BI.or_intro_l))))
      have hpull_pc :
          iprop(multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ Q_tc ∗
                tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                ownMtFrag (atTid tid (fragSigMask sm)) ∗ parentCont) ⊢
            iprop(parentCont ∗
                  (multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ Q_tc ∗
                   tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                   ownMtFrag (atTid tid (fragSigMask sm)))) := by
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono .rfl sep_swU)))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_swU))).trans ?_
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_swU)).trans ?_
        exact (Iris.BI.sep_mono .rfl sep_swU).trans sep_swU
      exact (hpull_pc.trans (Iris.BI.sep_mono .rfl hpack)).trans (Iris.BI.wand_elim .rfl)
    -- Rearrange the post-update state into `SI ∗ Parent ∗ Child`
    rw [ownMtFrag_op]
    have hre_out :
        iprop((ownMtStateAuth (Extra := Extra) ms1 ∗
               (ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ ownMtFrag childFrags)) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms1) ∗ multiThreaded ∗ multiThreaded) ∗
              ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (mkMsRaw retTid ef sveP sveC)) rem') ∗ Q_tc) ∗
              (ownExclMonAuth ms1 ∗ exclMonAt childTid none) ∗
              blockedRegsPoolU ms (ms.nextTid - 1) ∗
              tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗ childSpec ∗ parentCont) ⊢
          iprop((ownMtStateAuth ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms1) ∗
                 (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (mkMsRaw retTid ef sveP sveC)) rem') ∗
                 blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
                (multiThreaded ∗ ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 retTid })) ∗ Q_tc ∗
                 tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
                 ownMtFrag (atTid tid (fragSigMask sm)) ∗ parentCont) ∗
                (multiThreaded ∗ ownMtFrag childFrags ∗ exclMonAt childTid none ∗ childSpec)) := by
      have hsplit : ∀ A R1 R2 SA M1 M2 T Q EM EC Pool B1 B2 B3 CS PC : MtIPropFor Extra,
          iprop((A ∗ R1 ∗ R2) ∗ (SA ∗ M1 ∗ M2) ∗ (T ∗ Q) ∗ (EM ∗ EC) ∗ Pool ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC) ⊢
            iprop((A ∗ SA ∗ T ∗ Pool ∗ EM) ∗ (M1 ∗ R1 ∗ Q ∗ B1 ∗ B2 ∗ B3 ∗ PC) ∗ (M2 ∗ R2 ∗ EC ∗ CS)) := by
        intro A R1 R2 SA M1 M2 T Q EM EC Pool B1 B2 B3 CS PC
        have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
          Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
        have hpull2 : ∀ X1 X2 Y1 Y2 : MtIPropFor Extra,
            iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) ⊢ iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) := fun _ _ _ _ =>
          Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl (hsw _ _ _)).trans Iris.BI.sep_assoc.mpr)
        have s0 : iprop((EM ∗ EC) ∗ Pool ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC) ⊢
            iprop((Pool ∗ EM) ∗ (EC ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC)) :=
          (hpull2 EM EC Pool _).trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
        have s1 : iprop((A ∗ R1 ∗ R2) ∗ (SA ∗ M1 ∗ M2) ∗ (T ∗ Q) ∗ (EM ∗ EC) ∗ Pool ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC) ⊢
            iprop((A ∗ SA ∗ T ∗ Pool ∗ EM) ∗ ((R1 ∗ R2) ∗ (M1 ∗ M2) ∗ Q ∗ EC ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC)) := by
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl s0))).trans ?_
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hpull2 T Q (iprop(Pool ∗ EM)) _))).trans ?_
          refine (Iris.BI.sep_mono .rfl (hpull2 SA (iprop(M1 ∗ M2)) (iprop(T ∗ Pool ∗ EM)) _)).trans ?_
          exact hpull2 A (iprop(R1 ∗ R2)) (iprop(SA ∗ T ∗ Pool ∗ EM)) _
        refine s1.trans (Iris.BI.sep_mono .rfl ?_)
        calc iprop((R1 ∗ R2) ∗ (M1 ∗ M2) ∗ Q ∗ EC ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC)
            ⊢ iprop((R1 ∗ M1) ∗ (R2 ∗ M2) ∗ (Q ∗ EC ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC)) := by
              refine Iris.BI.sep_assoc.mpr.trans ?_
              refine (Iris.BI.sep_mono (hpull2 R1 R2 M1 M2) .rfl).trans Iris.BI.sep_assoc.mp
          _ ⊢ iprop((M1 ∗ R1) ∗ (Q ∗ B1 ∗ B2 ∗ B3 ∗ PC) ∗ (M2 ∗ R2 ∗ EC ∗ CS)) := by
              refine Iris.BI.sep_mono Iris.BI.sep_comm.mp ?_
              have hec : iprop(Q ∗ EC ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC) ⊢
                  iprop((EC ∗ CS) ∗ (Q ∗ B1 ∗ B2 ∗ B3 ∗ PC)) := by
                refine (hsw Q EC _).trans ?_
                have hcs : iprop(Q ∗ B1 ∗ B2 ∗ B3 ∗ CS ∗ PC) ⊢ iprop(CS ∗ (Q ∗ B1 ∗ B2 ∗ B3 ∗ PC)) :=
                  (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _)))).trans
                    ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _))).trans
                      ((Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _)))
                exact (Iris.BI.sep_mono .rfl hcs).trans Iris.BI.sep_assoc.mpr
              refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp hec).trans ?_
              refine (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_comm.mp).trans ?_
              exact Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
          _ ⊢ iprop((M1 ∗ R1 ∗ Q ∗ B1 ∗ B2 ∗ B3 ∗ PC) ∗ (M2 ∗ R2 ∗ EC ∗ CS)) := by
              refine Iris.BI.sep_assoc.mpr.trans ?_
              exact Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
      exact hsplit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine hre_out.trans (Iris.BI.sep_mono hsi1 (Iris.BI.sep_mono hparent_done hchild_done))
    |>.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
    exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono hwoken1 .rfl)

/-- First-thread-spawn `SYS_clone` (`220`) single-step rule returning `wpOneStepModeStop` with
    arbitrary child WP carrier `childWp` and parent postcondition `Post`.
    The child executes under a fresh logical TID `childTid` (`childTid ≠ tid ∧ 2 ≤ childTid`),
    while the parent receives an existential OS TID `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`). -/
theorem wpOneStepModeStop_clone_first_excl {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {childWp : WpCarrier Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜childTid ≠ tid ∧ 2 ≤ childTid⌝ -∗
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
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           Post (.runnable (pc + 4#64)))) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  have hagree : ∀ ms : GhostMtState, MtStateWfU ms →
      iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ singleThread (.own 1)) ⊢
        ⌜2 ≤ ms.nextTid⌝ := fun ms hwf => Iris.BI.pure_intro hwf.1
  have hupd : ∀ ms : GhostMtState, MtStateWfU ms →
      iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ singleThread (.own 1)) ⊢
        |==> iprop(ownSpawnAuth true ∗ multiThreaded ∗ multiThreaded) := by
    intro ms _
    cases hmt : mtIsMultiThreaded ms with
    | false =>
      refine spawn_transition.trans (Iris.BIUpdate.mono (Iris.BI.sep_mono .rfl ?_))
      exact multiThreaded_pers.trans
        (Iris.BI.intuitionistically_sep_idem.mpr.trans
          (Iris.BI.sep_mono Iris.BI.intuitionistically_elim Iris.BI.intuitionistically_elim))
    | true =>
      exact (spawnAuth_true_single_false (.own 1)).trans (Iris.BI.pure_elim' False.elim)
  exact wpOneStepModeStop_clone_core (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    (tidPred := fun c => 2 ≤ c) (childWp := childWp) (Post := Post)
    hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hagree hupd hTc

/-- First-thread-spawn `SYS_clone` (`220`) stepping rule over an arbitrary stopping predicate `stop`,
    consuming `singleThread (.own 1)`, transitioning to persistent `multiThreaded`, and delivering
    `exclMonAt childTid none` to the spawned child thread. -/
theorem wpStepModeStop_clone_first_excl {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepModeStop m prog stop tid E pc W := by
  intro childRb childTp
  refine Iris.BI.Entails.trans ?_
    (wpOneStepModeStop_clone_first_excl (dq := dq) (tp := tp) (sas := sas) (sm := sm)
      (childWp := W) (Post := threadContOf m W tid E)
      hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc)
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))))))
  exact Iris.BI.forall_mono fun c => Iris.BI.wand_mono (Iris.BI.pure_mono And.right) .rfl

/-- First-thread-spawn `SYS_clone` (`220`) stepping rule over an arbitrary stopping predicate `stop`,
    consuming `singleThread (.own 1)` and transitioning to persistent `multiThreaded`. -/
theorem wpStepModeStop_clone_first {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepModeStop m prog stop tid E pc W := by
  intro childRb childTp
  refine Iris.BI.Entails.trans ?_
    (wpStepModeStop_clone_first_excl (dq := dq) (tp := tp) (sas := sas) (sm := sm)
      hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc)
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))))))
  refine Iris.BI.forall_mono fun c => Iris.BI.wand_mono .rfl ?_
  exact Iris.BI.wand_mono
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))))) .rfl

/-- First-thread-spawn `SYS_clone` (`220`) stepping rule delivering `exclMonAt childTid none`. -/
theorem wpStepMode_clone_first_excl {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_clone_first_excl hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc

/-- First-thread-spawn `SYS_clone` (`220`) stepping rule consuming `singleThread (.own 1)`:
    - On thread-creation success, transitions `singleThread (.own 1)` to persistent `multiThreaded`
      (handing `multiThreaded` to BOTH parent and child!), spawns the child under fresh logical
      `childTid` (`2 ≤ childTid`), and returns existential OS `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`)
      in parent `X0`.
    - On kernel allocation failure (`-EAGAIN` / `-ENOMEM`), preserves `singleThread (.own 1)` and
      returns `err` in parent `X0`.
    Proved once on `.tot` and lifted to ANY `m : WpMode` (including `.div`!). -/
theorem wpStepMode_clone_first {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗ multiThreaded ∗
                regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_clone_first hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc

/-- Subsequent-thread-spawn `SYS_clone` (`220`) single-step rule returning `wpOneStepModeStop`
    with arbitrary child WP carrier `childWp` and parent postcondition `Post`.
    The child executes under a fresh logical TID `childTid` (`childTid ≠ tid ∧ 2 < childTid`),
    while the parent receives an existential OS TID `retTid` (`2 ≤ retTid < PID_MAX_LIMIT`). -/
theorem wpOneStepModeStop_clone_next_excl {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {childWp : WpCarrier Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜childTid ≠ tid ∧ 2 < childTid⌝ -∗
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
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           Post (.runnable (pc + 4#64)))) ⊢
      wpOneStepModeStop m prog stop childWp tid E pc Post := by
  have hagree : ∀ ms : GhostMtState, MtStateWfU ms →
      iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ multiThreaded) ⊢
        ⌜2 < ms.nextTid⌝ := by
    intro ms _
    cases hmt : mtIsMultiThreaded ms with
    | false =>
      exact spawnAuth_false_multi_false.trans (Iris.BI.pure_mono False.elim)
    | true =>
      have hgt : 2 < ms.nextTid := by
        have h : ms.nextTid > mainTid + 1 := of_decide_eq_true hmt
        change ms.nextTid > 1 + 1 at h
        exact h
      exact Iris.BI.pure_intro hgt
  have hupd : ∀ ms : GhostMtState, MtStateWfU ms →
      iprop(ownSpawnAuth (Extra := Extra) (mtIsMultiThreaded ms) ∗ multiThreaded) ⊢
        |==> iprop(ownSpawnAuth true ∗ multiThreaded ∗ multiThreaded) := by
    intro ms _
    cases hmt : mtIsMultiThreaded ms with
    | false =>
      exact spawnAuth_false_multi_false.trans (Iris.BI.pure_elim' False.elim)
    | true =>
      refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BIUpdate.intro
      exact multiThreaded_pers.trans
        (Iris.BI.intuitionistically_sep_idem.mpr.trans
          (Iris.BI.sep_mono Iris.BI.intuitionistically_elim Iris.BI.intuitionistically_elim))
  exact wpOneStepModeStop_clone_core
    (tidPred := fun c => 2 < c)
    (childWp := childWp) (Post := Post)
    hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hagree hupd hTc

/-- Subsequent-thread-spawn `SYS_clone` (`220`) stepping rule delivering `exclMonAt childTid none`
    to the spawned child thread. -/
theorem wpStepModeStop_clone_next_excl {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepModeStop m prog stop tid E pc W := by
  intro childRb childTp
  refine Iris.BI.Entails.trans ?_
    (wpOneStepModeStop_clone_next_excl (dq := dq) (tp := tp) (sas := sas) (sm := sm)
      (childWp := W) (Post := threadContOf m W tid E)
      hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc)
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))))))
  exact Iris.BI.forall_mono fun c => Iris.BI.wand_mono (Iris.BI.pure_mono And.right) .rfl

theorem wpStepModeStop_clone_next {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepModeStop m prog stop tid E pc W := by
  intro childRb childTp
  refine Iris.BI.Entails.trans ?_
    (wpStepModeStop_clone_next_excl (dq := dq) (tp := tp) (sas := sas) (sm := sm)
      hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc)
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))))))
  refine Iris.BI.forall_mono fun c => Iris.BI.wand_mono .rfl ?_
  exact Iris.BI.wand_mono
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left))))) .rfl

theorem wpStepMode_clone_next_excl {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_clone_next_excl hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc

/-- Subsequent-thread-spawn `SYS_clone` (`220`) stepping rule when `multiThreaded` already holds,
    complementing `wpStepMode_clone_first`. Proved once on `.tot` and valid for any `m : WpMode`. -/
theorem wpStepMode_clone_next {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {P_tc Q_tc : MtIPropFor Extra} {W : WpCarrier Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : (rb.x0 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED)
    (hsupp : (rb.x0 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64)
    (hnoPtid : (rb.x0 &&& CLONE_PARENT_SETTID) = 0#64)
    (hnoClrCtid : (rb.x0 &&& CLONE_CHILD_CLEARTID) = 0#64)
    (hTc : ∀ (os : Tid) (ms ms' : MtState),
      MtStep prog ms os ms' →
      TraceChanStep (Extra := Extra) (mtStepEffects prog ms os ms') P_tc Q_tc) :
    let childRb : MachineRegs := { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 }
    let childTp : BitVec 64 := if (rb.x0 &&& CLONE_SETTLS) != 0#64 then rb.x3 else tp
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0WordU))) ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          P_tc ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid childRb ∗
             tpidrOwnAt childTid .discard childTp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64))) -∗ W childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            Q_tc ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           W tid E (pc + 4#64))) ⊢
      wpStepMode m prog Φ_exit tid E pc W :=
  wpStepModeStop_clone_next hthreads halign hnr hflags hsupp hnoPtid hnoClrCtid hTc

end AtomSep.MtIris

end
