/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtAdequacy
public import ProofLib.Arm64.Core.MtSteps
public import ProofLib.Arm64.Core.ModelEffects
import ProofLib.Arm64.Core.Model
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelBasicSyscallsCore
import ProofLib.Core.ModelSignalSyscallsCore
import ProofLib.Arm64.Core.ModelSyscalls
import Iris.BI.DerivedLaws

/-!
# Bridge Between Single-Threaded `WorldUR` and Unified `MtIProp` (`ProofLib.Core.MtCoreBridge`)

- **Layer / Role**: Internal unified Iris bridge library (`ProofLib:Core`, untrusted).
- **Purpose**: Provides the bridge lemmas connecting single-threaded `Iris.UPred WorldUR`
  specifications and step rules to thread-indexed `MtIProp` (`AtomSep.MtIris`):
  1. Basic-update (`|==>`) lifters for ghost-only (`GhostOnly`), stop-trace/effects-only
     (`StopTraceOnly`), combined non-machine (`NonMachineOnly`), and machine-fragment
     (`ownMtFrag_bupd_of_world_bupd`) updates.
  2. Traced-execution (`ExecAtEffRaw`) vacuity and `bupd` absorption lifters
     (`authVacuous_execAtEffRaw`, `bupd_liftTidUPred_execAtEffRaw`).
  3. Dual-mode `UnifiedExecAt` / `SingleExecAt` / `MtExecAt` lifters (`unifiedExecAt_intro`,
     `singleExecAt_of_world_reaches`, `mtWp_of_wpOneStep_reaches`,
     `unifiedReaches_of_world_and_wpOneStep`, `unifiedReaches_of_rawStepAt4`,
     `unifiedReaches_of_rawStepAt4_nonSvc`, `unifiedReaches_of_rawStepAt4_svc`,
     `wpOneStep_bupd_post`, `wpOneStep_materialize_uninit`, `mtWp_materialize_uninit`,
     `unifiedExecAt_materialize_uninit`).
  4. Core `wpOneStep` instruction, non-special Linux syscall, and uninitialized `STXR` step rules
     (`not_isExclStoreInstr_of_exclFails_preserved`, `wpOneStep_pure_instr`, `wpOneStep_mem_read`,
     `wpOneStep_mem_write_uninit`, `wpOneStep_mem_write_ptsTo`, `wpOneStep_mrs_tpidr`,
     `wpOneStep_msr_tpidr`, `wpOneStep_sys_write_stdout*`, `wpOneStep_sys_write_stderr*`,
     `wpOneStep_sys_read_stdin*`, `wpOneStep_sys_rt_sigprocmask_null`,
     `wpOneStep_sys_ioctl_file`, `wpOneStep_sys_close`, `wpOneStep_stxr_uninit_laterFalse`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

/-! ## Internal BI, CMRA, & Slot Helpers -/

private theorem view_ext {A B : Type _} [OFE A] [UORA B] {R : Iris.ViewRel A B}
    {x y : Iris.View R} (h1 : x.auth = y.auth) (h2 : x.frag = y.frag) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private theorem uora_unit_right_id {α : Type _} [UORA α] (x : α) : x • UORA.unit = x :=
  ORA.comm.trans UORA.unit_left_id

private theorem ordN_of_inc {α : Type _} [ORA α] [IncOrd α] {n : Nat} {a b : α} (h : a ≼ b) :
    a ≼ₒ{n} b :=
  Ordered.ordN_of_ord n (IncOrd.inc_ord h)

private theorem assert_pure_mt {φ : Prop} {P : MtIProp} (h : P ⊢ (⌜φ⌝ : MtIProp)) :
    P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.and_intro h .rfl).trans (Iris.BI.pure_elim_left fun hp => mt_sep_pure_intro_l hp .rfl)

private theorem setSlot_getUCMRASlot_eq (i : GType) (γ : GName) [HasUnit (SlotElem i)]
    (x : SlotElem i) (r : IResUR Arm64MtGF) :
    getUCMRASlot i γ (setSlot i γ x r) = x := by
  unfold getUCMRASlot setSlot
  simp [genMap_alter_car_eq]

private theorem setSlot_getUCMRASlot_ne_slot {i j : GType} (hne : j ≠ i) (γi γj : GName)
    [HasUnit (SlotElem j)] (x : SlotElem i) (r : IResUR Arm64MtGF) :
    getUCMRASlot j γj (setSlot i γi x r) = getUCMRASlot j γj r := by
  unfold getUCMRASlot setSlot
  simp [hne]

private theorem setSlot_validN_frame (i : GType) (γ : GName)
    [HasUnit (SlotElem i)] [Unital (SlotElem i)]
    {k : Nat} {r rf : IResUR Arm64MtGF} {x : SlotElem i}
    (hvr : ✓{k} (r • rf))
    (hvx : ✓{k} (x • getUCMRASlot i γ rf)) :
    ✓{k} (setSlot i γ x r • rf) := by
  intro j m
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = γ
    · rcases hm with rfl
      change ✓{k} ((setSlot j m x r j).car m • (rf j).car m)
      simp only [setSlot, ↓reduceDIte, genMap_alter_car_eq]
      cases hrf : (rf j).car m with
      | none =>
        change ✓{k} x
        exact ORA.validN_op_left hvx
      | some y =>
        change ✓{k} (x • y)
        have hget : getUCMRASlot j m rf = y := by simp [getUCMRASlot, hrf]
        rw [hget] at hvx
        exact hvx
    · have hv0 : ✓{k} ((r j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((setSlot j γ x r j).car m • (rf j).car m)
      simpa [setSlot, genMap_alter_car_ne _ hm] using hv0
  · have hv0 : ✓{k} ((r j).car m • (rf j).car m) := hvr j m
    change ✓{k} ((setSlot i γ x r j).car m • (rf j).car m)
    simpa [setSlot, hj] using hv0

private theorem option_op_eq_none_l {α : Type} [ORA α] {a b : Option α}
    (h : a • b = none) : a = none := by
  cases a with
  | none => rfl
  | some _ => cases b <;> cases h

private theorem threadCpuFrag_op_eq_empty_l {a b : ThreadCpuFrag}
    (h : a • b = {}) : a = {} := by
  have hr : a.regs = none := option_op_eq_none_l (congrArg ThreadCpuFrag.regs h)
  have ht : a.tpidr = none := option_op_eq_none_l (congrArg ThreadCpuFrag.tpidr h)
  have hsas : a.sigAltStack = none := option_op_eq_none_l (congrArg ThreadCpuFrag.sigAltStack h)
  have hsm : a.sigMask = none := option_op_eq_none_l (congrArg ThreadCpuFrag.sigMask h)
  have hsp : a.sigPending = none := option_op_eq_none_l (congrArg ThreadCpuFrag.sigPending h)
  have hx : a.exclBound = ⟨none⟩ := by
    have hxb := congrArg ThreadCpuFrag.exclBound h
    simp only [ThreadCpuFrag.op_exclBound] at hxb
    cases ha : a.exclBound with
    | mk o =>
      cases o with
      | none => rfl
      | some k =>
        have hxb' : ExclBound.opOpt (some k) b.exclBound.bound = none := by
          rw [ha] at hxb
          exact congrArg ExclBound.bound hxb
        cases hb : b.exclBound.bound <;> simp [ExclBound.opOpt, hb] at hxb'
  have hdit : a.dit = none := option_op_eq_none_l (congrArg ThreadCpuFrag.dit h)
  have hmon : a.exclMon = none := option_op_eq_none_l (congrArg ThreadCpuFrag.exclMon h)
  have haddr : a.exclMonAddr = none := option_op_eq_none_l (congrArg ThreadCpuFrag.exclMonAddr h)
  have hconc : a.concExclMonAddr = none := option_op_eq_none_l (congrArg ThreadCpuFrag.concExclMonAddr h)
  exact ThreadCpuFrag.ext hr ht hx hsas hsm hsp hdit hmon haddr hconc

private theorem sharedLinuxOnly_op {a b : LinuxMemFrag}
    (ha : SharedLinuxOnly a) (hb : SharedLinuxOnly b) : SharedLinuxOnly (a • b) := by
  refine ⟨?_, ?_, ?_⟩
  · change a.os.sigAltStack • b.os.sigAltStack = none; rw [ha.1, hb.1]; rfl
  · change a.os.sigMask • b.os.sigMask = none; rw [ha.2.1, hb.2.1]; rfl
  · change a.os.sigPending • b.os.sigPending = none; rw [ha.2.2, hb.2.2]; rfl

private theorem sharedLinuxOnly_mono_r {a b : LinuxMemFrag}
    (h : SharedLinuxOnly (a • b)) : SharedLinuxOnly b := by
  have hcomm : SharedLinuxOnly (b • a) := by rw [ORA.comm]; exact h
  exact ⟨option_op_eq_none_l hcomm.1, option_op_eq_none_l hcomm.2.1, option_op_eq_none_l hcomm.2.2⟩

private theorem mtMachineRelProp_mono_right {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelProp ms (a • b)) : MtMachineRelProp ms b :=
  mtMachineRelProp_mono_left (ORA.comm (x := b) (y := a) ▸ h)

/-! ## 1. `bupd` Lifters (`WorldUR` → `MtIProp`) -/

/-- Predicate asserting that a `UPred WorldUR` depends only on the `GhostUR` component (`w.2.2`). -/
def GhostOnly (P : Iris.UPred WorldUR) : Prop :=
  ∀ (n : Nat) (w1 w2 : ValidAt WorldUR n), w1.val.2.2 = w2.val.2.2 → P.holds n w1 → P.holds n w2

theorem ghostOnly_iff (P : Iris.UPred WorldUR) :
    GhostOnly P ↔
      ∀ (n : Nat) (w1 w2 : ValidAt WorldUR n), w1.val.2.2 = w2.val.2.2 → P.holds n w1 → P.holds n w2 :=
  Iff.rfl

/-- Predicate asserting that a `UPred WorldUR` depends only on the `StopTraceUR` component (`w.2.1`). -/
def StopTraceOnly (P : Iris.UPred WorldUR) : Prop :=
  ∀ (n : Nat) (w1 w2 : ValidAt WorldUR n), w1.val.2.1 = w2.val.2.1 → P.holds n w1 → P.holds n w2

theorem stopTraceOnly_iff (P : Iris.UPred WorldUR) :
    StopTraceOnly P ↔
      ∀ (n : Nat) (w1 w2 : ValidAt WorldUR n), w1.val.2.1 = w2.val.2.1 → P.holds n w1 → P.holds n w2 :=
  Iff.rfl

/-- Predicate asserting that a `UPred WorldUR` depends only on the non-machine components
    `(StopTraceUR, GhostUR)` (`w.2`). -/
def NonMachineOnly (P : Iris.UPred WorldUR) : Prop :=
  ∀ (n : Nat) (w1 w2 : ValidAt WorldUR n), w1.val.2 = w2.val.2 → P.holds n w1 → P.holds n w2

theorem nonMachineOnly_iff (P : Iris.UPred WorldUR) :
    NonMachineOnly P ↔
      ∀ (n : Nat) (w1 w2 : ValidAt WorldUR n), w1.val.2 = w2.val.2 → P.holds n w1 → P.holds n w2 :=
  Iff.rfl

theorem nonMachineOnly_of_ghostOnly {P : Iris.UPred WorldUR} (h : GhostOnly P) :
    NonMachineOnly P :=
  fun n w1 w2 heq hp => h n w1 w2 (congrArg Prod.snd heq) hp

theorem nonMachineOnly_of_stopTraceOnly {P : Iris.UPred WorldUR} (h : StopTraceOnly P) :
    NonMachineOnly P :=
  fun n w1 w2 heq hp => h n w1 w2 (congrArg Prod.fst heq) hp

theorem ghostOnly_emp : GhostOnly (iprop(emp) : Iris.UPred WorldUR) :=
  fun n _ w2 _ _ => (Iris.BI.Affine.affine (P := (iprop(⌜True⌝) : Iris.UPred WorldUR))) n w2 trivial

theorem ghostOnly_pure (φ : Prop) : GhostOnly (iprop(⌜φ⌝) : Iris.UPred WorldUR) :=
  fun _ _ _ _ h => h

theorem ghostOnly_ownGhost (g : GhostUR) :
    GhostOnly (UPred.ownM (M := WorldUR) (UORA.unit, UORA.unit, g)) := by
  intro n w1 w2 heq hord
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
  have hc_eq : w1.val = (UORA.unit, UORA.unit, g) • c :=
    Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
  have hg : w2.val.2.2 = g • c.2.2 := by
    rw [← heq]
    exact congrArg (fun w : WorldUR => w.2.2) hc_eq
  refine ordN_of_inc ⟨(w2.val.1, w2.val.2.1, c.2.2), ?_⟩
  exact Prod.ext (UORA.unit_left_id (α := MachineUR)).symm
    (Prod.ext (UORA.unit_left_id (α := StopTraceUR)).symm hg)

theorem ghostOnly_sep {P Q : Iris.UPred WorldUR} (hP : GhostOnly P) (hQ : GhostOnly Q) :
    GhostOnly iprop(P ∗ Q) := by
  intro n w1 w2 heq ⟨a, b, hord, ha, hb⟩
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
  have hc_eq : w1.val = (a • b) • c :=
    Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
  have hvg : ✓{n} ((a.2.2 • b.2.2) • c.2.2) := by
    have h1 : w1.val.2.2 = (a.2.2 • b.2.2) • c.2.2 := congrArg (fun w : WorldUR => w.2.2) hc_eq
    rw [← h1]
    exact w1.property.2.2
  have hv_ab : ✓{n} (a.2.2 • b.2.2) := ORA.validN_op_left hvg
  let a' : WorldUR := (UORA.unit, UORA.unit, a.2.2)
  let b' : WorldUR := (UORA.unit, UORA.unit, b.2.2)
  have hva' : ✓{n} a' := ⟨UORA.unit_valid.validN, UORA.unit_valid.validN, ORA.validN_op_left hv_ab⟩
  have hvb' : ✓{n} b' := ⟨UORA.unit_valid.validN, UORA.unit_valid.validN, ORA.validN_op_right hv_ab⟩
  have hord' : (a' • b') ≼ₒ{n} w2.val := by
    refine ordN_of_inc ⟨(w2.val.1, w2.val.2.1, c.2.2), ?_⟩
    have hg : w2.val.2.2 = (a.2.2 • b.2.2) • c.2.2 := by
      rw [← heq]
      exact congrArg (fun w : WorldUR => w.2.2) hc_eq
    have h1 : w2.val.1 = ((UORA.unit : MachineUR) • UORA.unit) • w2.val.1 := by
      rw [UORA.unit_left_id, UORA.unit_left_id]
    have h2 : w2.val.2.1 = ((UORA.unit : StopTraceUR) • UORA.unit) • w2.val.2.1 := by
      rw [UORA.unit_left_id, UORA.unit_left_id]
    exact Prod.ext h1 (Prod.ext h2 hg)
  have hva_orig : ✓{n} a := ORA.validN_op_left (ORA.validN_of_ordN hord w1.property)
  have hvb_orig : ✓{n} b := ORA.validN_op_right (ORA.validN_of_ordN hord w1.property)
  exact ⟨a', b', hord',
    hP n ⟨a, hva_orig⟩ ⟨a', hva'⟩ rfl ha,
    hQ n ⟨b, hvb_orig⟩ ⟨b', hvb'⟩ rfl hb⟩

theorem ghostOnly_exists {α : Sort _} {Φ : α → Iris.UPred WorldUR}
    (h : ∀ a, GhostOnly (Φ a)) : GhostOnly iprop(∃ a, Φ a) := by
  rintro n w1 w2 heq ⟨_, ⟨a, rfl⟩, ha⟩
  exact ⟨Φ a, ⟨a, rfl⟩, h a n w1 w2 heq ha⟩

theorem ghostOnly_forall {α : Sort _} {Φ : α → Iris.UPred WorldUR}
    (h : ∀ a, GhostOnly (Φ a)) : GhostOnly iprop(∀ a, Φ a) := by
  rintro n w1 w2 heq hfa _ ⟨a, rfl⟩
  exact h a n w1 w2 heq (hfa _ ⟨a, rfl⟩)

theorem ghostOnly_and {P Q : Iris.UPred WorldUR} (hP : GhostOnly P) (hQ : GhostOnly Q) :
    GhostOnly iprop(P ∧ Q) :=
  fun n w1 w2 heq ⟨hp, hq⟩ => ⟨hP n w1 w2 heq hp, hQ n w1 w2 heq hq⟩

theorem ghostOnly_or {P Q : Iris.UPred WorldUR} (hP : GhostOnly P) (hQ : GhostOnly Q) :
    GhostOnly iprop(P ∨ Q) :=
  fun n w1 w2 heq h => h.elim (fun hp => Or.inl (hP n w1 w2 heq hp)) (fun hq => Or.inr (hQ n w1 w2 heq hq))

theorem ghostOnly_pers {P : Iris.UPred WorldUR} (hP : GhostOnly P) :
    GhostOnly iprop(□ P) := by
  intro n w1 w2 heq hp
  have hcore_g : (ORA.core w1.val).2.2 = (ORA.core w2.val).2.2 := by
    change ORA.core w1.val.2.2 = ORA.core w2.val.2.2
    rw [heq]
  exact ⟨(Iris.BI.Affine.affine (P := (iprop(⌜True⌝) : Iris.UPred WorldUR))) n w2 trivial,
    hP n ⟨ORA.core w1.val, ORA.validN_core w1.property⟩
      ⟨ORA.core w2.val, ORA.validN_core w2.property⟩ hcore_g hp.2⟩

theorem stopTraceOnly_emp : StopTraceOnly (iprop(emp) : Iris.UPred WorldUR) :=
  fun n _ w2 _ _ => (Iris.BI.Affine.affine (P := (iprop(⌜True⌝) : Iris.UPred WorldUR))) n w2 trivial

theorem stopTraceOnly_pure (φ : Prop) : StopTraceOnly (iprop(⌜φ⌝) : Iris.UPred WorldUR) :=
  fun _ _ _ _ h => h

theorem stopTraceOnly_ownStopTrace (st : StopTraceUR) :
    StopTraceOnly (UPred.ownM (M := WorldUR) (UORA.unit, st, UORA.unit)) := by
  intro n w1 w2 heq hord
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
  have hc_eq : w1.val = (UORA.unit, st, UORA.unit) • c :=
    Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
  have hst : w2.val.2.1 = st • c.2.1 := by
    rw [← heq]
    exact congrArg (fun w : WorldUR => w.2.1) hc_eq
  refine ordN_of_inc ⟨(w2.val.1, c.2.1, w2.val.2.2), ?_⟩
  exact Prod.ext (UORA.unit_left_id (α := MachineUR)).symm
    (Prod.ext hst (UORA.unit_left_id (α := GhostUR)).symm)

theorem stopTraceOnly_sep {P Q : Iris.UPred WorldUR}
    (hP : StopTraceOnly P) (hQ : StopTraceOnly Q) : StopTraceOnly iprop(P ∗ Q) := by
  intro n w1 w2 heq ⟨a, b, hord, ha, hb⟩
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
  have hc_eq : w1.val = (a • b) • c :=
    Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
  have hvst : ✓{n} ((a.2.1 • b.2.1) • c.2.1) := by
    have h1 : w1.val.2.1 = (a.2.1 • b.2.1) • c.2.1 := congrArg (fun w : WorldUR => w.2.1) hc_eq
    rw [← h1]
    exact w1.property.2.1
  have hv_ab : ✓{n} (a.2.1 • b.2.1) := ORA.validN_op_left hvst
  let a' : WorldUR := (UORA.unit, a.2.1, UORA.unit)
  let b' : WorldUR := (UORA.unit, b.2.1, UORA.unit)
  have hva' : ✓{n} a' := ⟨UORA.unit_valid.validN, ORA.validN_op_left hv_ab, UORA.unit_valid.validN⟩
  have hvb' : ✓{n} b' := ⟨UORA.unit_valid.validN, ORA.validN_op_right hv_ab, UORA.unit_valid.validN⟩
  have hord' : (a' • b') ≼ₒ{n} w2.val := by
    refine ordN_of_inc ⟨(w2.val.1, c.2.1, w2.val.2.2), ?_⟩
    have hst : w2.val.2.1 = (a.2.1 • b.2.1) • c.2.1 := by
      rw [← heq]
      exact congrArg (fun w : WorldUR => w.2.1) hc_eq
    have h1 : w2.val.1 = ((UORA.unit : MachineUR) • UORA.unit) • w2.val.1 := by
      rw [UORA.unit_left_id, UORA.unit_left_id]
    have h3 : w2.val.2.2 = ((UORA.unit : GhostUR) • UORA.unit) • w2.val.2.2 := by
      rw [UORA.unit_left_id, UORA.unit_left_id]
    exact Prod.ext h1 (Prod.ext hst h3)
  have hva_orig : ✓{n} a := ORA.validN_op_left (ORA.validN_of_ordN hord w1.property)
  have hvb_orig : ✓{n} b := ORA.validN_op_right (ORA.validN_of_ordN hord w1.property)
  exact ⟨a', b', hord',
    hP n ⟨a, hva_orig⟩ ⟨a', hva'⟩ rfl ha,
    hQ n ⟨b, hvb_orig⟩ ⟨b', hvb'⟩ rfl hb⟩

theorem stopTraceOnly_exists {α : Sort _} {Φ : α → Iris.UPred WorldUR}
    (h : ∀ a, StopTraceOnly (Φ a)) : StopTraceOnly iprop(∃ a, Φ a) := by
  rintro n w1 w2 heq ⟨_, ⟨a, rfl⟩, ha⟩
  exact ⟨Φ a, ⟨a, rfl⟩, h a n w1 w2 heq ha⟩

theorem nonMachineOnly_emp : NonMachineOnly (iprop(emp) : Iris.UPred WorldUR) :=
  nonMachineOnly_of_ghostOnly ghostOnly_emp

theorem nonMachineOnly_pure (φ : Prop) : NonMachineOnly (iprop(⌜φ⌝) : Iris.UPred WorldUR) :=
  nonMachineOnly_of_ghostOnly (ghostOnly_pure φ)

theorem nonMachineOnly_ownGhost (g : GhostUR) :
    NonMachineOnly (UPred.ownM (M := WorldUR) (UORA.unit, UORA.unit, g)) :=
  nonMachineOnly_of_ghostOnly (ghostOnly_ownGhost g)

theorem nonMachineOnly_ownStopTrace (st : StopTraceUR) :
    NonMachineOnly (UPred.ownM (M := WorldUR) (UORA.unit, st, UORA.unit)) :=
  nonMachineOnly_of_stopTraceOnly (stopTraceOnly_ownStopTrace st)

theorem nonMachineOnly_sep {P Q : Iris.UPred WorldUR}
    (hP : NonMachineOnly P) (hQ : NonMachineOnly Q) : NonMachineOnly iprop(P ∗ Q) := by
  intro n w1 w2 heq ⟨a, b, hord, ha, hb⟩
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
  have hc_eq : w1.val = (a • b) • c :=
    Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
  have hv2 : ✓{n} ((a.2 • b.2) • c.2) := by
    have h1 : w1.val.2 = (a.2 • b.2) • c.2 := congrArg Prod.snd hc_eq
    rw [← h1]
    exact w1.property.2
  have hv_ab : ✓{n} (a.2 • b.2) := ORA.validN_op_left hv2
  let a' : WorldUR := (UORA.unit, a.2)
  let b' : WorldUR := (UORA.unit, b.2)
  have hva' : ✓{n} a' := ⟨UORA.unit_valid.validN, ORA.validN_op_left hv_ab⟩
  have hvb' : ✓{n} b' := ⟨UORA.unit_valid.validN, ORA.validN_op_right hv_ab⟩
  have hord' : (a' • b') ≼ₒ{n} w2.val := by
    refine ordN_of_inc ⟨(w2.val.1, c.2), ?_⟩
    have h2 : w2.val.2 = (a.2 • b.2) • c.2 := by
      rw [← heq]
      exact congrArg Prod.snd hc_eq
    have h1 : w2.val.1 = ((UORA.unit : MachineUR) • UORA.unit) • w2.val.1 := by
      rw [UORA.unit_left_id, UORA.unit_left_id]
    exact Prod.ext h1 h2
  have hva_orig : ✓{n} a := ORA.validN_op_left (ORA.validN_of_ordN hord w1.property)
  have hvb_orig : ✓{n} b := ORA.validN_op_right (ORA.validN_of_ordN hord w1.property)
  exact ⟨a', b', hord',
    hP n ⟨a, hva_orig⟩ ⟨a', hva'⟩ rfl ha,
    hQ n ⟨b, hvb_orig⟩ ⟨b', hvb'⟩ rfl hb⟩

theorem nonMachineOnly_exists {α : Sort _} {Φ : α → Iris.UPred WorldUR}
    (h : ∀ a, NonMachineOnly (Φ a)) : NonMachineOnly iprop(∃ a, Φ a) := by
  rintro n w1 w2 heq ⟨_, ⟨a, rfl⟩, ha⟩
  exact ⟨Φ a, ⟨a, rfl⟩, h a n w1 w2 heq ha⟩

/-- Lift any `bupd` update between `NonMachineOnly` (`StopTraceUR` / `GhostUR`) propositions
    in `UPred WorldUR` to `MtIProp`. -/
theorem liftTidUPred_bupd_nonMachine (tid : Tid)
    {P Q : Iris.UPred WorldUR}
    (hP : NonMachineOnly P) (hQ : NonMachineOnly Q)
    (h : P ⊢ |==> Q) :
    liftTidUPred tid P ⊢ |==> liftTidUPred tid Q := by
  intro n r hpr k rf hlek hvr
  let st_r : StopTraceUR := getUCMRASlot 3 StopTraceGName r.val
  let g_r : GhostUR := getUCMRASlot 4 GhostGName r.val
  let st_f : StopTraceUR := getUCMRASlot 3 StopTraceGName rf
  let g_f : GhostUR := getUCMRASlot 4 GhostGName rf
  have hvw0 : ✓{n} ((UORA.unit, st_r, g_r) : WorldUR) :=
    ⟨UORA.unit_valid.validN,
     getUCMRASlot_validN 3 StopTraceGName r.property,
     getUCMRASlot_validN 4 GhostGName r.property⟩
  let w0 : ValidAt WorldUR n := ⟨(UORA.unit, st_r, g_r), hvw0⟩
  have hp_w0 : P.holds n w0 :=
    hP n ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩ w0
      (by simp [w0, st_r, g_r, projTidWorld_eq]) ((liftTidUPred_holds_iff tid P n r).mp hpr)
  have hvw_frame : ✓{k} (w0.val • ((UORA.unit, st_f, g_f) : WorldUR)) := by
    have hv3 := getUCMRASlot_validN 3 StopTraceGName hvr
    have hv4 := getUCMRASlot_validN 4 GhostGName hvr
    rw [getUCMRASlot_op] at hv3 hv4
    refine ⟨?_, hv3, hv4⟩
    change ✓{k} ((UORA.unit : MachineUR) • (UORA.unit : MachineUR))
    rw [UORA.unit_left_id]
    exact UORA.unit_valid.validN
  obtain ⟨w', hvw', hq'⟩ := h n w0 hp_w0 k (UORA.unit, st_f, g_f) hlek hvw_frame
  let r1 : IResUR Arm64MtGF := setSlot 3 StopTraceGName w'.2.1 r.val
  let r' : IResUR Arm64MtGF := setSlot 4 GhostGName w'.2.2 r1
  have hr1_v : ✓{k} (r1 • rf) :=
    setSlot_validN_frame 3 StopTraceGName hvr hvw'.2.1
  have hr'_v : ✓{k} (r' • rf) :=
    setSlot_validN_frame 4 GhostGName hr1_v hvw'.2.2
  refine ⟨r', hr'_v, ?_⟩
  rw [liftTidUPred_holds_iff]
  have hproj_eq : w'.2 = (projTidWorld tid r').2 := by
    rw [projTidWorld_eq]
    have h3 : getUCMRASlot 3 StopTraceGName r' = w'.2.1 := by
      dsimp only [r', r1]
      rw [setSlot_getUCMRASlot_ne_slot (by decide), setSlot_getUCMRASlot_eq]
    have h4 : getUCMRASlot 4 GhostGName r' = w'.2.2 := by
      dsimp only [r']
      rw [setSlot_getUCMRASlot_eq]
    exact Prod.ext h3.symm h4.symm
  exact hQ k ⟨w', ORA.validN_op_left hvw'⟩
    ⟨projTidWorld tid r', projTidWorld_validN tid (ORA.validN_op_left hr'_v)⟩ hproj_eq hq'

/-- Lift any `bupd` update between `GhostOnly` propositions in `UPred WorldUR` to `MtIProp`. -/
theorem liftTidUPred_bupd_ghost (tid : Tid)
    {P Q : Iris.UPred WorldUR}
    (hP : GhostOnly P) (hQ : GhostOnly Q)
    (h : P ⊢ |==> Q) :
    liftTidUPred tid P ⊢ |==> liftTidUPred tid Q :=
  liftTidUPred_bupd_nonMachine tid (nonMachineOnly_of_ghostOnly hP) (nonMachineOnly_of_ghostOnly hQ) h

/-- Lift any `bupd` update between `StopTraceOnly` propositions in `UPred WorldUR` to `MtIProp`. -/
theorem liftTidUPred_bupd_stopTrace (tid : Tid)
    {P Q : Iris.UPred WorldUR}
    (hP : StopTraceOnly P) (hQ : StopTraceOnly Q)
    (h : P ⊢ |==> Q) :
    liftTidUPred tid P ⊢ |==> liftTidUPred tid Q :=
  liftTidUPred_bupd_nonMachine tid (nonMachineOnly_of_stopTraceOnly hP)
    (nonMachineOnly_of_stopTraceOnly hQ) h

private theorem exclMonOptRel_mono_l {mon : Bool}
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonOptRel mon (a • b)) : ExclMonOptRel mon a := by
  cases b with
  | none => cases a <;> exact h
  | some _ =>
    cases a with
    | none => trivial
    | some _ => exact False.elim h

private theorem exclMonOptRel_valid_b {mon : Bool}
    {x : Option (Iris.Excl (DiscreteVal (Option Bool)))} (h : ExclMonOptRel mon x) : ✓ x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

private theorem exclMonUnknownOnly_of_both {x : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (hf : ExclMonOptRel false x) (ht : ExclMonOptRel true x) : ExclMonUnknownOnly x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim hf
    | excl v =>
      rcases v with ⟨o⟩
      cases o with
      | none => trivial
      | some b =>
        cases b with
        | false => exact Bool.noConfusion ht
        | true => exact Bool.noConfusion hf

private theorem exclMonAddrUnknownOnly_of_none
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRel none x) : ExclMonAddrUnknownOnly x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim h
    | excl v =>
      rcases v with ⟨o⟩
      cases o with
      | none => trivial
      | some _ => cases h

private theorem exclMonAddr_none_of_op_unknown
    {sMon : Option (BitVec 64 × Nat)}
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRel sMon (ORA.op x (some (Iris.Excl.excl ⟨none⟩)))) : x = none := by
  cases x with
  | none => rfl
  | some _ => exact False.elim h

private theorem machineRelPropOom_set_exclMon_hw {allowOom : Bool} {s : State} {f : MachineFrag}
    (e : Option (Iris.Excl (DiscreteVal (Option Bool)))) (hw : HwMonFrag) :
    MachineRelPropOom allowOom s { f with exclMon := e, hwMon := hw } ↔ MachineRelPropOom allowOom s f := by
  rw [show MachineRelPropOom allowOom s { f with exclMon := e, hwMon := hw } ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom s { f with exclMon := e, hwMon := hw } from Iff.rfl,
      show MachineRelPropOom allowOom s f ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom s f from Iff.rfl,
      machineRelPropOomCore_iff_linux, machineRelPropOomCore_iff_linux]
  rfl

private theorem machineRelPropOom_set_exclMon_state {allowOom : Bool} {s : State} {f : MachineFrag}
    (mon : Option ExclMonitor) :
    MachineRelPropOom allowOom { s with exclMon := mon } f ↔ MachineRelPropOom allowOom s f := by
  rw [show MachineRelPropOom allowOom { s with exclMon := mon } f ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom { s with exclMon := mon } f from Iff.rfl,
      show MachineRelPropOom allowOom s f ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom s f from Iff.rfl,
      machineRelPropOomCore_iff_linux, machineRelPropOomCore_iff_linux]
  rfl

/-- Lift any single-threaded machine-fragment frame-preserving update `ownFrag f1 ⊢ |==> ownFrag f2`
    to `ownMtFrag (atTid tid f1) ⊢ |==> ownMtFrag (atTid tid f2)`, provided `f2` does not conjure
    per-thread CPU ownership when `f1` held none (`toThreadCpu f1 = {} → toThreadCpu f2 = {}`). -/
theorem ownMtFrag_bupd_of_world_bupd (tid : Tid) {f1 f2 : MachineFrag}
    (hno_new : toThreadCpu f1 = {} → toThreadCpu f2 = {})
    (h : ownFrag f1 ⊢ |==> ownFrag f2) :
    (ownMtFrag (atTid tid f1) : MtIProp) ⊢ |==> ownMtFrag (atTid tid f2) := by
  have hsingle_upd :
      ∀ (allowOom mon : Bool) (s : State) (bf : MachineFrag),
        UserVaMapped s.mem → SigStateInvCore s.os → s.fpcr = 0#32 → s.sve.pendingMovprfx = none →
        MachineRelPropOom allowOom s (f1 • bf) →
        ExclMonOptRel mon (f1 • bf).exclMon →
        HwMonRel arm64LinuxCpuView s (f1 • bf).hwMon →
        MachineRelPropOom allowOom s (f2 • bf) ∧
        ExclMonOptRel mon (f2 • bf).exclMon ∧
        HwMonRel arm64LinuxCpuView s (f2 • bf).hwMon := by
    intro allowOom mon s bf hva hsig hfpcr hmov hrel hmon hhw
    have hv_f1 : ✓{0} (machineFragWorld f1) := by
      have hrel1 : MachineRelPropOom allowOom s f1 :=
        machineRelPropOomCore_mono arm64LinuxCpuView hrel ⟨bf, rfl⟩
      have hmon1 : ExclMonOptRel mon f1.exclMon := exclMonOptRel_mono_l hmon
      have hhw1 : HwMonRel arm64LinuxCpuView s f1.hwMon := hwMonRel_mono_left arm64LinuxCpuView hhw
      exact ⟨⟨⟨(s, allowOom, mon)⟩, hva, hsig, ⟨hfpcr, hmov⟩, hrel1, hmon1, hhw1⟩,
        UORA.unit_valid.validN, UORA.unit_valid.validN⟩
    let authBf : MachineUR := (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) • (◯V bf : MachineUR)
    let wf : WorldUR := (authBf, UORA.unit, UORA.unit)
    have hv_op : ✓{0} (machineFragWorld f1 • wf) := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨Iris.DFrac.valid_own_one, ⟨(s, allowOom, mon)⟩, Iris.OFE.Dist.rfl, hva, hsig,
          ⟨hfpcr, hmov⟩, ?_, ?_, ?_⟩
        · change MachineRelPropOom allowOom s (f1 • ((UORA.unit : MachineFrag) • bf))
          rw [UORA.unit_left_id]; exact hrel
        · change ExclMonOptRel mon (f1 • ((UORA.unit : MachineFrag) • bf)).exclMon
          rw [UORA.unit_left_id]; exact hmon
        · change HwMonRel arm64LinuxCpuView s (f1 • ((UORA.unit : MachineFrag) • bf)).hwMon
          rw [UORA.unit_left_id]; exact hhw
      · change ✓{0} (ORA.op (UORA.unit : StopTraceUR) UORA.unit)
        rw [UORA.unit_left_id]; exact UORA.unit_valid.validN
      · change ✓{0} (ORA.op (UORA.unit : GhostUR) UORA.unit)
        rw [UORA.unit_left_id]; exact UORA.unit_valid.validN
    have hown1 : (ownFrag f1).holds 0 ⟨machineFragWorld f1, hv_f1⟩ :=
      ordN_of_inc ⟨UORA.unit, (uora_unit_right_id _).symm⟩
    obtain ⟨w', hvw', hown2⟩ :=
      h 0 ⟨machineFragWorld f1, hv_f1⟩ hown1 0 wf (Nat.le_refl 0) hv_op
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hown2
    have hc_eq : w' = machineFragWorld f2 • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    have hvw_f2 : ✓{0} (((◯V f2 : MachineUR) • authBf) • c.1) := by
      have hv1 : ✓{0} (w'.1 • authBf) := hvw'.1
      have hw1 : w'.1 = (◯V f2 : MachineUR) • c.1 := congrArg Prod.fst hc_eq
      rw [hw1] at hv1
      have hcomm : ((◯V f2 : MachineUR) • c.1) • authBf =
          ((◯V f2 : MachineUR) • authBf) • c.1 := by
        calc ((◯V f2 : MachineUR) • c.1) • authBf
            = (◯V f2 : MachineUR) • (c.1 • authBf) := ORA.assoc.symm
          _ = (◯V f2 : MachineUR) • (authBf • c.1) := by rw [ORA.comm (x := c.1) (y := authBf)]
          _ = ((◯V f2 : MachineUR) • authBf) • c.1 := ORA.assoc
      rwa [← hcomm]
    have hv_res := ORA.validN_op_left hvw_f2
    rcases hv_res with ⟨_, a', ha', _, _, _, hrel2, hmon2, hhw2⟩
    have ha_eq : (⟨(s, allowOom, mon)⟩ : DiscreteVal (State × Bool × Bool)) = a' := Iris.toAgree.inj ha'
    subst ha_eq
    refine ⟨?_, ?_, ?_⟩
    · change MachineRelPropOom allowOom s (f2 • ((UORA.unit : MachineFrag) • bf)) at hrel2
      rwa [UORA.unit_left_id] at hrel2
    · change ExclMonOptRel mon (f2 • ((UORA.unit : MachineFrag) • bf)).exclMon at hmon2
      rwa [UORA.unit_left_id] at hmon2
    · change HwMonRel arm64LinuxCpuView s (f2 • ((UORA.unit : MachineFrag) • bf)).hwMon at hhw2
      rwa [UORA.unit_left_id] at hhw2
  have hmt_step_some :
      ∀ (mode : ExecMode) (allowOom : Bool) (ms : GhostMtState) (ts : ThreadState) (mf : MtMachineFrag),
        ms.threads tid = some ts →
        MtMachineViewRel 0 ⟨(mode, allowOom, ms)⟩ (atTid tid f1 • mf) →
        MtMachineViewRel 0 ⟨(mode, allowOom, ms)⟩ (atTid tid f2 • mf) := by
    intro mode allowOom ms ts mf hts hview
    rcases hview with ⟨hva, hsig, hrel, hconc, htot, hfpcr, hmov, hhw⟩
    let monTid : Bool :=
      match mode with
      | .conc => false
      | .total => ts.exclMon.isSome
      | .totalMon mons =>
        match mons.find? (fun p => p.1 == tid) with
        | some (_, b) => b
        | none => ts.exclMon.isSome
    have hsig_ts : SigStateInvCore (ms.toThreadSingle ts).os :=
      ⟨(hsig.2 tid ts hts).1, (hsig.2 tid ts hts).2, hsig.1⟩
    have hfpcr_ts : (ms.toThreadSingle ts).fpcr = 0#32 := mtFpcrInv_toThreadSingle hfpcr hts
    have hmov_ts : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmov tid ts hts
    have hsplit := (mtMachineRelPropOom_threadSingle_iff hts _).mp hrel
    have hrel_ts : MachineRelPropOom allowOom (ms.toThreadSingle ts) (f1 • projectTid tid mf) := by
      simpa [projectTid_op, projectTid_atTid] using hsplit.2.1
    have hmon_ts : ExclMonOptRel monTid (f1 • projectTid tid mf).exclMon := by
      cases mode with
      | conc =>
        have h1 := exclMonUnknownOnly_exclMonOptRel false ((hconc rfl).2.2 tid)
        simpa [monTid, projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu,
          ThreadCpuFrag.op_exclMon] using h1
      | total =>
        have h1 := htot trivial tid ts hts
        simpa [monTid, projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu,
          ThreadCpuFrag.op_exclMon] using h1
      | totalMon mons =>
        have h1 := htot trivial tid
        cases hfind : mons.find? (fun p => p.1 == tid) with
        | some p =>
          rw [hfind] at h1
          simpa [monTid, hfind, projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu,
            ThreadCpuFrag.op_exclMon] using h1
        | none =>
          rw [hfind] at h1
          simpa [monTid, hfind, projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu,
            ThreadCpuFrag.op_exclMon] using h1 ts hts
    have hhw_ts : HwMonRel arm64LinuxCpuView (ms.toThreadSingle ts) (f1 • projectTid tid mf).hwMon := by
      refine ⟨?_, hhw.2.1, hhw.2.2⟩
      rw [← projectTid_atTid tid f1, ← projectTid_op]
      dsimp only [projectTid, arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle]
      cases mode with
      | conc =>
        have hu := hhw.1.1 tid
        cases hx : ((atTid tid f1 • mf).threads tid).exclMonAddr with
        | none => trivial
        | some e => cases e with
          | invalid => rw [hx] at hu; exact False.elim hu
          | excl v =>
            rcases v with ⟨o⟩
            cases o with
            | none => trivial
            | some _ => rw [hx] at hu; exact False.elim hu
      | total => exact hhw.1.1 tid ts hts
      | totalMon mons => exact hhw.1.1 tid ts hts
    obtain ⟨hsingle2, hmon2, hhw2⟩ :=
      hsingle_upd allowOom monTid (ms.toThreadSingle ts) (projectTid tid mf)
        hva hsig_ts hfpcr_ts hmov_ts hrel_ts hmon_ts hhw_ts
    have hsh_mf : SharedLinuxOnly mf.linux := sharedLinuxOnly_mono_r hrel.2.1
    have hsh2 : SharedLinuxOnly (atTid tid f2 • mf).linux :=
      sharedLinuxOnly_op (toLinuxShared_sharedOnly f2) hsh_mf
    have hhw2_valid : ✓ (f2 • projectTid tid mf).hwMon := hwMonRel_valid arm64LinuxCpuView hhw2
    have hrel2 : MtMachineRelPropOom allowOom ms (atTid tid f2 • mf) := by
      have hdit_tid : ✓ ((atTid tid f2 • mf).threads tid).dit := by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hsplit.2.2.2.1
      have hmon_tid : ✓ ((atTid tid f2 • mf).threads tid).exclMon := by
        have h1 := exclMonOptRel_valid_b hmon2
        simpa [projectTid, MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon] using h1
      have hconc_tid : ✓ ((atTid tid f2 • mf).threads tid).concExclMonAddr := by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr] using
          hsplit.2.2.2.2.2.2
      rw [mtMachineRelPropOom_threadSingle_iff hts]
      refine ⟨hsh2, by rwa [projectTid_op, projectTid_atTid], fun t hne_t hne_f => ?_,
        hdit_tid, hmon_tid, by rwa [projectTid_op, projectTid_atTid], hconc_tid⟩
      have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr hne_t
      have hne_f1 : (atTid tid f1 • mf).threads t ≠ {} := by
        change (if (t == tid) = true then toThreadCpu f1 else {}) • mf.threads t ≠ {}
        change (if (t == tid) = true then toThreadCpu f2 else {}) • mf.threads t ≠ {} at hne_f
        simpa only [hbeq_f, Bool.false_eq_true, ↓reduceIte] using hne_f
      obtain ⟨ts', hts', htr'⟩ := hrel.1 t hne_f1
      refine ⟨ts', hts', ?_⟩
      change ThreadCpuRel ts' ((if (t == tid) = true then toThreadCpu f2 else {}) • mf.threads t)
      change ThreadCpuRel ts' ((if (t == tid) = true then toThreadCpu f1 else {}) • mf.threads t) at htr'
      simpa only [hbeq_f, Bool.false_eq_true, ↓reduceIte] using htr'
    have hconc2 : mode = .conc →
        MtTpidrDiscardOnly (atTid tid f2 • mf) ∧
        MtDitRel ms (atTid tid f2 • mf) ∧
        MtExclMonUnknownOnly (atTid tid f2 • mf) := fun hc => by
      obtain ⟨hdisc, hdit, hmonU⟩ := hconc hc
      have hf1_rel : MachineRelPropOom allowOom (ms.toThreadSingle ts) f1 :=
        machineRelPropOomCore_mono arm64LinuxCpuView hrel_ts ⟨projectTid tid mf, rfl⟩
      have hf1_hw : HwMonRel arm64LinuxCpuView (ms.toThreadSingle ts) f1.hwMon :=
        hwMonRel_mono_left arm64LinuxCpuView hhw_ts
      have hdisc_f1 : TpidrDiscardOnly f1.tpidr :=
        (mtTpidrDiscardOnly_atTid_iff tid f1).mp (mtTpidrDiscardOnly_mono_left hdisc)
      have hmon_f1 : ExclMonUnknownOnly f1.exclMon :=
        (mtExclMonUnknownOnly_atTid_iff tid f1).mp (mtExclMonUnknownOnly_mono_left hmonU)
      have hdisc_f2 : TpidrDiscardOnly f2.tpidr :=
        tpidrDiscardOnly_of_machineRelPropOom_fpu hf1_rel hdisc_f1
          (fun bf hr => by
            let bf0 : MachineFrag := { bf with exclMon := none, hwMon := {} }
            have hr0 : MachineRelPropOom allowOom (ms.toThreadSingle ts) (f1 • bf0) := by
              let fb1 : MachineFrag := f1 • bf
              have heq : f1 • bf0 = { fb1 with exclMon := ORA.op f1.exclMon none, hwMon := ORA.op f1.hwMon {} } := rfl
              rw [heq, machineRelPropOom_set_exclMon_hw]
              exact hr
            have hmon0 : ExclMonOptRel false (f1 • bf0).exclMon := by
              change ExclMonOptRel false (ORA.op f1.exclMon none)
              rw [show ORA.op f1.exclMon none = f1.exclMon from ORA.comm.trans UORA.unit_left_id]
              exact exclMonUnknownOnly_exclMonOptRel false hmon_f1
            have hhw0 : HwMonRel arm64LinuxCpuView (ms.toThreadSingle ts) (f1 • bf0).hwMon := by
              change HwMonRel arm64LinuxCpuView (ms.toThreadSingle ts) (ORA.op f1.hwMon {})
              rw [show ORA.op f1.hwMon {} = f1.hwMon from uora_unit_right_id _]
              exact hf1_hw
            have hr2 := (hsingle_upd allowOom false (ms.toThreadSingle ts) bf0
              hva hsig_ts hfpcr_ts hmov_ts hr0 hmon0 hhw0).1
            let fb2 : MachineFrag := f2 • bf
            have heq2 : f2 • bf0 = { fb2 with exclMon := ORA.op f2.exclMon none, hwMon := ORA.op f2.hwMon {} } := rfl
            rw [heq2, machineRelPropOom_set_exclMon_hw] at hr2
            exact hr2)
      have hdit2 : MtDitRel ms (atTid tid f2 • mf) := fun t hne => by
        have hdit_eq : ((atTid tid f2 • mf).threads t).dit = ((atTid tid f1 • mf).threads t).dit := by
          change ((atTid tid f2).threads t).dit • (mf.threads t).dit =
            ((atTid tid f1).threads t).dit • (mf.threads t).dit
          have h1 : ((atTid tid f1).threads t).dit = none := by dsimp only [atTid]; split <;> rfl
          have h2 : ((atTid tid f2).threads t).dit = none := by dsimp only [atTid]; split <;> rfl
          rw [h1, h2]
        rw [hdit_eq] at hne ⊢
        exact hdit t hne
      have hf1_rel_u : MachineRelPropOom allowOom (ms.toThreadSingle ts) (f1 • (UORA.unit : MachineFrag)) := by
        rw [uora_unit_right_id]; exact hf1_rel
      have hf1_hw_u : HwMonRel arm64LinuxCpuView (ms.toThreadSingle ts) (f1 • (UORA.unit : MachineFrag)).hwMon := by
        rw [uora_unit_right_id]; exact hf1_hw
      have hmon_f2_false : ExclMonOptRel false f2.exclMon := by
        have h0 := (hsingle_upd allowOom false (ms.toThreadSingle ts) UORA.unit
          hva hsig_ts hfpcr_ts hmov_ts hf1_rel_u
          (by rw [uora_unit_right_id]; exact exclMonUnknownOnly_exclMonOptRel false hmon_f1)
          hf1_hw_u).2.1
        rwa [uora_unit_right_id] at h0
      have hmon_f2_true : ExclMonOptRel true f2.exclMon := by
        have h0 := (hsingle_upd allowOom true (ms.toThreadSingle ts) UORA.unit
          hva hsig_ts hfpcr_ts hmov_ts hf1_rel_u
          (by rw [uora_unit_right_id]; exact exclMonUnknownOnly_exclMonOptRel true hmon_f1)
          hf1_hw_u).2.1
        rwa [uora_unit_right_id] at h0
      exact ⟨mtTpidrDiscardOnly_op ((mtTpidrDiscardOnly_atTid_iff tid f2).mpr hdisc_f2)
               (mtTpidrDiscardOnly_mono_right hdisc),
             hdit2,
             mtExclMonUnknownOnly_op_of_valid
               ((mtExclMonUnknownOnly_atTid_iff tid f2).mpr (exclMonUnknownOnly_of_both hmon_f2_false hmon_f2_true))
               (mtExclMonUnknownOnly_mono_right hmonU)
               (mtMachineRelPropOom_valid hrel2)⟩
    have htot2 : ((fun m : ExecMode => match m with | .conc => False | _ => True) mode) →
        MtModeExclMonRel mode ms (atTid tid f2 • mf) := fun ht_ok => by
      cases mode with
      | conc => exact False.elim ht_ok
      | total =>
        intro t ts' hts'
        by_cases ht : t = tid
        · subst ht
          rw [hts] at hts'; cases hts'
          simpa [monTid, projectTid, MtMachineFrag.op_threads, atTid,
            toThreadCpu, ThreadCpuFrag.op_exclMon] using hmon2
        · have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr ht
          have h1 := htot trivial t ts' hts'
          change ExclMonOptRel ts'.exclMon.isSome (((if (t == tid) = true then toThreadCpu f2 else {}) • mf.threads t).exclMon)
          change ExclMonOptRel ts'.exclMon.isSome (((if (t == tid) = true then toThreadCpu f1 else {}) • mf.threads t).exclMon) at h1
          simpa only [hbeq_f, Bool.false_eq_true, ↓reduceIte] using h1
      | totalMon mons =>
        intro t
        by_cases ht : t = tid
        · subst ht
          cases hfind : mons.find? (fun p => p.1 == t) with
          | some p =>
            simpa [monTid, hfind, projectTid, MtMachineFrag.op_threads, atTid,
              toThreadCpu, ThreadCpuFrag.op_exclMon] using hmon2
          | none =>
            intro ts' hts'
            rw [hts] at hts'; cases hts'
            simpa [monTid, hfind, projectTid, MtMachineFrag.op_threads,
              atTid, toThreadCpu, ThreadCpuFrag.op_exclMon] using hmon2
        · have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr ht
          have h1 := htot trivial t
          have hth_eq : ((atTid tid f2 • mf).threads t).exclMon = ((atTid tid f1 • mf).threads t).exclMon := by
            simp only [MtMachineFrag.op_threads, atTid, hbeq_f, Bool.false_eq_true, ↓reduceIte]
          cases hfind : mons.find? (fun p => p.1 == t) with
          | some p => rw [hfind] at h1; rwa [hth_eq]
          | none => rw [hfind] at h1; intro ts' hts'; rw [hth_eq]; exact h1 ts' hts'
    have hhw2_mt : MtHwMonRel mode ms (atTid tid f2 • mf) := by
      refine ⟨?_, hhw2.2.1, hhw2.2.2⟩
      cases mode with
      | conc =>
        have hconc_eq : ∀ t, ((atTid tid f2 • mf).threads t).concExclMonAddr =
            ((atTid tid f1 • mf).threads t).concExclMonAddr := fun t => by
          simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
          split <;> rfl
        have hf1_unk : ExclMonAddrUnknownOnly f1.hwMon.exclMonAddr :=
          (mtExclMonAddrUnknownOnly_atTid_iff tid f1).mp (mtExclMonAddrUnknownOnly_mono_left hhw.1.1)
        have hmf_unk : MtExclMonAddrUnknownOnly mf := mtExclMonAddrUnknownOnly_mono_right hhw.1.1
        let sNone : State := { ms.toThreadSingle ts with exclMon := none }
        have hf1_rel_none : MachineRelPropOom allowOom sNone (f1 • (UORA.unit : MachineFrag)) := by
          rw [uora_unit_right_id, machineRelPropOom_set_exclMon_state]
          exact machineRelPropOomCore_mono arm64LinuxCpuView hrel_ts ⟨projectTid tid mf, rfl⟩
        have hmon_f1 : ExclMonUnknownOnly f1.exclMon :=
          (mtExclMonUnknownOnly_atTid_iff tid f1).mp (mtExclMonUnknownOnly_mono_left (hconc rfl).2.2)
        have hf1_hw_none : HwMonRel arm64LinuxCpuView sNone (f1 • (UORA.unit : MachineFrag)).hwMon := by
          rw [uora_unit_right_id]
          have h1 := hwMonRel_mono_left arm64LinuxCpuView hhw_ts
          refine ⟨?_, h1.2.1, h1.2.2⟩
          change ExclMonAddrRel none f1.hwMon.exclMonAddr
          cases hx : f1.hwMon.exclMonAddr with
          | none => trivial
          | some e => cases e with
            | invalid => rw [hx] at hf1_unk; exact False.elim hf1_unk
            | excl v =>
              rcases v with ⟨o⟩
              cases o with
              | none => trivial
              | some _ => rw [hx] at hf1_unk; exact False.elim hf1_unk
        have hhw_f2_none : HwMonRel arm64LinuxCpuView sNone f2.hwMon := by
          have h0 := (hsingle_upd allowOom false sNone UORA.unit
            hva hsig_ts hfpcr_ts hmov_ts hf1_rel_none
            (by rw [uora_unit_right_id]; exact exclMonUnknownOnly_exclMonOptRel false hmon_f1)
            hf1_hw_none).2.2
          rwa [uora_unit_right_id] at h0
        have hf2_unk : ExclMonAddrUnknownOnly f2.hwMon.exclMonAddr :=
          exclMonAddrUnknownOnly_of_none hhw_f2_none.1
        have hunk2 : MtExclMonAddrUnknownOnly (atTid tid f2 • mf) := by
          intro t
          by_cases ht : t = tid
          · subst ht
            have hv_addr : ✓ (f2.hwMon.exclMonAddr • (mf.threads t).exclMonAddr) := hhw2_valid.1
            have hm_u : ExclMonAddrUnknownOnly (mf.threads t).exclMonAddr := hmf_unk t
            simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
              ThreadCpuFrag.op_exclMonAddr]
            cases h1 : f2.hwMon.exclMonAddr with
            | none =>
              rw [show ORA.op (none : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))))
                (mf.threads t).exclMonAddr = (mf.threads t).exclMonAddr from UORA.unit_left_id]
              exact hm_u
            | some e1 =>
              cases h2 : (mf.threads t).exclMonAddr with
              | none =>
                rw [show ORA.op (some e1) (none : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))))
                  = some e1 from ORA.comm.trans UORA.unit_left_id]
                rwa [← h1]
              | some e2 => rw [h1, h2] at hv_addr; exact False.elim hv_addr
          · have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr ht
            have h1 := hhw.1.1 t
            change ExclMonAddrUnknownOnly (((if (t == tid) = true then toThreadCpu f2 else {}) • mf.threads t).exclMonAddr)
            change ExclMonAddrUnknownOnly (((if (t == tid) = true then toThreadCpu f1 else {}) • mf.threads t).exclMonAddr) at h1
            simpa only [hbeq_f, Bool.false_eq_true, ↓reduceIte] using h1
        refine ⟨hunk2,
          fun t ts' hts' => by rw [hconc_eq t]; exact hhw.1.2.1 t ts' hts',
          fun t => by rw [hconc_eq t]; exact hhw.1.2.2.1 t,
          fun t ⟨he2, hc2⟩ => ?_⟩
        rw [hconc_eq t] at hc2
        by_cases ht : t = tid
        · subst ht
          have he1 : ((atTid t f1 • mf).threads t).exclMonAddr = none :=
            mtExclMonAddrConcDisjoint_excl_none_of_conc_some hhw.1.2.2.2 hc2
          have h1_none : f1.hwMon.exclMonAddr = none := by
            have h0 : f1.hwMon.exclMonAddr • (mf.threads t).exclMonAddr = none := by
              simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr] using he1
            exact option_op_eq_none_l h0
          have hmf_none : (mf.threads t).exclMonAddr = none := by
            have h0 : (mf.threads t).exclMonAddr • f1.hwMon.exclMonAddr = none := by
              rw [ORA.comm]
              simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr] using he1
            exact option_op_eq_none_l h0
          let bfBlock : MachineFrag := { (UORA.unit : MachineFrag) with hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }
          have hr_blk : MachineRelPropOom allowOom sNone (f1 • bfBlock) := by
            have heq : f1 • bfBlock = { f1 with exclMon := ORA.op f1.exclMon none, hwMon := ORA.op f1.hwMon bfBlock.hwMon } :=
              MachineFragCore.ext
                (uora_unit_right_id f1.regs) (uora_unit_right_id f1.tpidr)
                (uora_unit_right_id f1.dataMem) (uora_unit_right_id f1.codeMem)
                (uora_unit_right_id f1.exclBound) (uora_unit_right_id f1.os)
                rfl (uora_unit_right_id f1.rxStage) rfl
            rw [heq, machineRelPropOom_set_exclMon_hw]
            rw [uora_unit_right_id] at hf1_rel_none
            exact hf1_rel_none
          have hmon_blk : ExclMonOptRel false (f1 • bfBlock).exclMon := by
            change ExclMonOptRel false (ORA.op f1.exclMon none)
            rw [show ORA.op f1.exclMon none = f1.exclMon from ORA.comm.trans UORA.unit_left_id]
            exact exclMonUnknownOnly_exclMonOptRel false hmon_f1
          have hhw_blk : HwMonRel arm64LinuxCpuView sNone (f1 • bfBlock).hwMon := by
            have h1 := hwMonRel_mono_left arm64LinuxCpuView hhw_ts
            refine ⟨?_, ?_, ?_, ?_⟩
            · change ExclMonAddrRel none (ORA.op f1.hwMon.exclMonAddr (some (Iris.Excl.excl ⟨none⟩)))
              rw [h1_none]; trivial
            · intro ag hag
              change ORA.op f1.hwMon.zvaGranule none = some ag at hag
              rw [show ORA.op f1.hwMon.zvaGranule none = f1.hwMon.zvaGranule from ORA.comm.trans UORA.unit_left_id] at hag
              exact h1.2.1 ag hag
            · intro ag hag
              change ORA.op f1.hwMon.cacheLine none = some ag at hag
              rw [show ORA.op f1.hwMon.cacheLine none = f1.hwMon.cacheLine from ORA.comm.trans UORA.unit_left_id] at hag
              exact h1.2.2.1 ag hag
            · intro ag hag
              change ORA.op f1.hwMon.cpuBits none = some ag at hag
              rw [show ORA.op f1.hwMon.cpuBits none = f1.hwMon.cpuBits from ORA.comm.trans UORA.unit_left_id] at hag
              exact h1.2.2.2 ag hag
          have hhw_f2_blk := (hsingle_upd allowOom false sNone bfBlock
            hva hsig_ts hfpcr_ts hmov_ts hr_blk hmon_blk hhw_blk).2.2
          have hf2_none : f2.hwMon.exclMonAddr = none := exclMonAddr_none_of_op_unknown hhw_f2_blk.1
          simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf2_none, hmf_none] at he2
          cases he2
        · have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr ht
          have he1 : ((atTid tid f1 • mf).threads t).exclMonAddr.isSome = true := by
            change ((if (t == tid) = true then toThreadCpu f1 else {}) • mf.threads t).exclMonAddr.isSome = true
            change ((if (t == tid) = true then toThreadCpu f2 else {}) • mf.threads t).exclMonAddr.isSome = true at he2
            simpa only [hbeq_f, Bool.false_eq_true, ↓reduceIte] using he2
          exact hhw.1.2.2.2 t ⟨he1, hc2⟩
      | total =>
        refine ⟨fun t ts' hts' => ?_, fun t => ?_⟩
        · by_cases ht : t = tid
          · subst ht
            rw [hts] at hts'; cases hts'
            have hhw2' := hhw2.1
            rw [← projectTid_atTid t f2, ← projectTid_op] at hhw2'
            exact hhw2'
          · have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr ht
            have h1 := hhw.1.1 t ts' hts'
            have hth_eq : ((atTid tid f2 • mf).threads t).exclMonAddr = ((atTid tid f1 • mf).threads t).exclMonAddr := by
              simp only [MtMachineFrag.op_threads, atTid, hbeq_f, Bool.false_eq_true, ↓reduceIte]
            rwa [hth_eq]
        · have hconc_eq : ((atTid tid f2 • mf).threads t).concExclMonAddr =
              ((atTid tid f1 • mf).threads t).concExclMonAddr := by
            simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
            split <;> rfl
          rw [hconc_eq]; exact hhw.1.2 t
      | totalMon mons =>
        refine ⟨fun t ts' hts' => ?_, fun t => ?_⟩
        · by_cases ht : t = tid
          · subst ht
            rw [hts] at hts'; cases hts'
            have hhw2' := hhw2.1
            rw [← projectTid_atTid t f2, ← projectTid_op] at hhw2'
            exact hhw2'
          · have hbeq_f : (t == tid) = false := beq_eq_false_iff_ne.mpr ht
            have h1 := hhw.1.1 t ts' hts'
            have hth_eq : ((atTid tid f2 • mf).threads t).exclMonAddr = ((atTid tid f1 • mf).threads t).exclMonAddr := by
              simp only [MtMachineFrag.op_threads, atTid, hbeq_f, Bool.false_eq_true, ↓reduceIte]
            rwa [hth_eq]
        · have hconc_eq : ((atTid tid f2 • mf).threads t).concExclMonAddr =
              ((atTid tid f1 • mf).threads t).concExclMonAddr := by
            simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
            split <;> rfl
          rw [hconc_eq]; exact hhw.1.2 t
    exact ⟨hva, hsig, hrel2, hconc2, htot2, hfpcr, hmov, hhw2_mt⟩
  have hmt_step :
      ∀ (st : ExecMode × Bool × GhostMtState) (mf : MtMachineFrag),
        MtMachineViewRel 0 ⟨st⟩ (atTid tid f1 • mf) →
        MtMachineViewRel 0 ⟨st⟩ (atTid tid f2 • mf) := by
    rintro ⟨mode, allowOom, ms⟩ mf hview
    cases hts : ms.threads tid with
    | some ts => exact hmt_step_some mode allowOom ms ts mf hts hview
    | none =>
      rcases hview with ⟨hva, hsig, hrel, hconc, htot, hfpcr, hmov, hhw⟩
      have htf1_empty : (atTid tid f1 • mf).threads tid = {} := by
        by_cases hne : (atTid tid f1 • mf).threads tid = {}
        · exact hne
        · exfalso; obtain ⟨ts, hts', _⟩ := hrel.1 tid hne; rw [hts] at hts'; cases hts'
      have hf1_cpu : toThreadCpu f1 = {} :=
        threadCpuFrag_op_eq_empty_l (by simpa [MtMachineFrag.op_threads, atTid] using htf1_empty)
      have hmf_cpu : mf.threads tid = {} :=
        threadCpuFrag_op_eq_empty_l (by rw [ORA.comm]; simpa [MtMachineFrag.op_threads, atTid] using htf1_empty)
      have hf2_cpu : toThreadCpu f2 = {} := hno_new hf1_cpu
      have htf2_empty : (atTid tid f2 • mf).threads tid = {} := by
        change (if (tid == tid) = true then toThreadCpu f2 else {}) • mf.threads tid = {}
        simp only [beq_self_eq_true, ↓reduceIte, hf2_cpu, hmf_cpu]; exact UORA.unit_left_id
      let ms1 : GhostMtState := ms.setThread tid {}
      have hts1 : ms1.threads tid = some {} := by simp [ms1, GhostMtState.threads_setThread]
      have hsig1 : MtSigStateInv ms1 := by
        refine ⟨hsig.1, fun t ts ht => ?_⟩
        simp only [ms1, GhostMtState.threads_setThread] at ht
        by_cases heq : t = tid
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at ht; cases ht; exact ⟨rfl, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
          exact hsig.2 t ts ht
      have hrel1 : MtMachineRelPropOom allowOom ms1 (atTid tid f1 • mf) := by
        refine ⟨fun t hne => ?_, hrel.2.1,
          (linuxMemRelOom_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms1.toLinuxOsState)
            rfl rfl rfl rfl rfl rfl hrel.2.1).mp hrel.2.2.1, hrel.2.2.2⟩
        by_cases heq : t = tid
        · subst heq; exact absurd htf1_empty hne
        · obtain ⟨ts', hts', htr'⟩ := hrel.1 t hne
          exact ⟨ts', by simp [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, hts'], htr'⟩
      have hfpcr1 : MtFpcrInv ms1 := by
        intro t ts ht
        simp only [ms1, GhostMtState.threads_setThread] at ht
        by_cases heq : t = tid
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at ht; cases ht; rfl
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
          exact hfpcr t ts ht
      have hmov1 : MtMovprfxInv ms1 := fun t ts ht => by
        simp only [ms1, GhostMtState.threads_setThread] at ht
        by_cases heq : t = tid
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at ht; cases ht; rfl
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
          exact hmov t ts ht
      have hconc1 : mode = .conc → MtTpidrDiscardOnly (atTid tid f1 • mf) ∧
          MtDitRel ms1 (atTid tid f1 • mf) ∧ MtExclMonUnknownOnly (atTid tid f1 • mf) := fun hc => by
        refine ⟨(hconc hc).1, fun t hne => ?_, (hconc hc).2.2⟩
        by_cases heq : t = tid
        · subst heq; exfalso; rw [htf1_empty] at hne; exact hne rfl
        · obtain ⟨ts', hts', hdt⟩ := (hconc hc).2.1 t hne
          exact ⟨ts', by simp [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, hts'], hdt⟩
      have htot1 : ((fun m : ExecMode => match m with | .conc => False | _ => True) mode) →
          MtModeExclMonRel mode ms1 (atTid tid f1 • mf) := fun ht_ok => by
        cases mode with
        | conc => exact False.elim ht_ok
        | total =>
          intro t ts' ht
          by_cases heq : t = tid
          · subst heq; rw [htf1_empty]; trivial
          · simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
            exact htot trivial t ts' ht
        | totalMon mons =>
          intro t
          by_cases heq : t = tid
          · subst heq
            cases mons.find? (fun p => p.1 == t) with
            | some _ => rw [htf1_empty]; trivial
            | none => intro _ _; rw [htf1_empty]; trivial
          · have h1 := htot trivial t
            cases hfind : mons.find? (fun p => p.1 == t) with
            | some _ => rw [hfind] at h1; exact h1
            | none =>
              rw [hfind] at h1
              intro ts' ht
              simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
              exact h1 ts' ht
      have hhw1 : MtHwMonRel mode ms1 (atTid tid f1 • mf) := by
        refine ⟨?_, hhw.2.1, hhw.2.2⟩
        cases mode with
        | conc =>
          refine ⟨hhw.1.1, fun t ts' ht => ?_, hhw.1.2.2.1, hhw.1.2.2.2⟩
          by_cases heq : t = tid
          · subst heq; rw [htf1_empty]; trivial
          · simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
            exact hhw.1.2.1 t ts' ht
        | total =>
          refine ⟨fun t ts' ht => ?_, hhw.1.2⟩
          by_cases heq : t = tid
          · subst heq; rw [htf1_empty]; trivial
          · simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
            exact hhw.1.1 t ts' ht
        | totalMon mons =>
          refine ⟨fun t ts' ht => ?_, hhw.1.2⟩
          by_cases heq : t = tid
          · subst heq; rw [htf1_empty]; trivial
          · simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ht
            exact hhw.1.1 t ts' ht
      obtain ⟨_, _, hrel2_1, hconc2_1, htot2_1, _, _, hhw2_1⟩ :=
        hmt_step_some mode allowOom ms1 {} mf hts1
          ⟨hva, hsig1, hrel1, hconc1, htot1, hfpcr1, hmov1, hhw1⟩
      refine ⟨hva, hsig, ?_, ?_, ?_, hfpcr, hmov, ?_⟩
      · refine ⟨fun t hne_f => ?_, hrel2_1.2.1,
          (linuxMemRelOom_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms1.toLinuxOsState)
            rfl rfl rfl rfl rfl rfl hrel2_1.2.1).mpr hrel2_1.2.2.1, hrel2_1.2.2.2⟩
        by_cases ht : t = tid
        · subst ht; exact absurd htf2_empty hne_f
        · obtain ⟨ts', hts', htr'⟩ := hrel2_1.1 t hne_f
          simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts'
          exact ⟨ts', hts', htr'⟩
      · intro hc
        refine ⟨(hconc2_1 hc).1, fun t hne => ?_, (hconc2_1 hc).2.2⟩
        by_cases ht : t = tid
        · subst ht; exfalso; rw [htf2_empty] at hne; exact hne rfl
        · obtain ⟨ts', hts', hdt⟩ := (hconc2_1 hc).2.1 t hne
          simp only [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts'
          exact ⟨ts', hts', hdt⟩
      · intro ht_ok
        cases mode with
        | conc => exact False.elim ht_ok
        | total =>
          intro t ts' ht
          by_cases heq : t = tid
          · subst heq; rw [hts] at ht; cases ht
          · exact htot2_1 trivial t ts' (by simpa [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq] using ht)
        | totalMon mons =>
          intro t
          by_cases heq : t = tid
          · subst heq
            cases mons.find? (fun p => p.1 == t) with
            | some _ => rw [htf2_empty]; trivial
            | none => intro _ ht; rw [hts] at ht; cases ht
          · have h1 := htot2_1 trivial t
            cases hfind : mons.find? (fun p => p.1 == t) with
            | some _ => rw [hfind] at h1; exact h1
            | none =>
              rw [hfind] at h1
              intro ts' ht
              exact h1 ts' (by simpa [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq] using ht)
      · refine ⟨?_, hhw2_1.2.1, hhw2_1.2.2⟩
        cases mode with
        | conc =>
          refine ⟨hhw2_1.1.1, fun t ts' ht => ?_, hhw2_1.1.2.2.1, hhw2_1.1.2.2.2⟩
          by_cases heq : t = tid
          · subst heq; rw [hts] at ht; cases ht
          · exact hhw2_1.1.2.1 t ts' (by simpa [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq] using ht)
        | total =>
          refine ⟨fun t ts' ht => ?_, hhw2_1.1.2⟩
          by_cases heq : t = tid
          · subst heq; rw [hts] at ht; cases ht
          · exact hhw2_1.1.1 t ts' (by simpa [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq] using ht)
        | totalMon mons =>
          refine ⟨fun t ts' ht => ?_, hhw2_1.1.2⟩
          by_cases heq : t = tid
          · subst heq; rw [hts] at ht; cases ht
          · exact hhw2_1.1.1 t ts' (by simpa [ms1, GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr heq] using ht)
  unfold ownMtFrag ownMachineRaw
  refine ownUCMRA_update 2 MachineGName ?_
  intro n mf hv
  cases mf with
  | none =>
    obtain ⟨st, hview⟩ := hv
    have h1 : MtMachineViewRel 0 st (atTid tid f1 • (UORA.unit : MtMachineFrag)) := by
      rwa [uora_unit_right_id]
    have h2 := hmt_step st.val UORA.unit h1
    rw [uora_unit_right_id] at h2
    exact ⟨st, h2⟩
  | some y =>
    change ✓{n} ((◯V atTid tid f1 : MtMachineUR) • y) at hv
    change ✓{n} ((◯V atTid tid f2 : MtMachineUR) • y)
    cases ha : y.auth with
    | none =>
      have hv' : ∃ st : DiscreteVal (ExecMode × Bool × GhostMtState), MtMachineViewRel n st (atTid tid f1 • y.frag) := by
        have hy : ((◯V atTid tid f1 : MtMachineUR) • y) =
            Iris.View.mk none (atTid tid f1 • y.frag) := by
          apply view_ext
          · change ORA.op (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (ExecMode × Bool × GhostMtState)))) y.auth = none
            rw [ha]; rfl
          · rfl
        rwa [hy] at hv
      obtain ⟨st, hview⟩ := hv'
      have hy2 : ((◯V atTid tid f2 : MtMachineUR) • y) =
          Iris.View.mk none (atTid tid f2 • y.frag) := by
        apply view_ext
        · change ORA.op (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (ExecMode × Bool × GhostMtState)))) y.auth = none
          rw [ha]; rfl
        · rfl
      rw [hy2]
      exact ⟨st, hmt_step st.val y.frag hview⟩
    | some p =>
      rcases p with ⟨dq, ag⟩
      have hv0 : ✓{n} (Iris.View.mk (some (dq, ag)) (atTid tid f1 • y.frag) : MtMachineUR) := by
        have hy : ((◯V atTid tid f1 : MtMachineUR) • y) =
            Iris.View.mk (some (dq, ag)) (atTid tid f1 • y.frag) := by
          apply view_ext
          · change ORA.op (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (ExecMode × Bool × GhostMtState)))) y.auth = some (dq, ag)
            rw [ha]; rfl
          · rfl
        rwa [hy] at hv
      obtain ⟨hdq, st, hag, hview⟩ := hv0
      have hy2 : ((◯V atTid tid f2 : MtMachineUR) • y) =
          Iris.View.mk (some (dq, ag)) (atTid tid f2 • y.frag) := by
        apply view_ext
        · change ORA.op (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (ExecMode × Bool × GhostMtState)))) y.auth = some (dq, ag)
          rw [ha]; rfl
        · rfl
      rw [hy2]
      exact ⟨hdq, st, hag, hmt_step st.val y.frag hview⟩

/-! ## 2. `ExecAtEffRaw` Lifters -/

/-- `ExecAtEffRaw` is `AuthVacuous` because `StateInterpOom` owns full machine authority
    (`Dfrac.own 1`). -/
theorem authVacuous_execAtEffRaw (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    AuthVacuous (ExecAtEffRaw onExit pc) := by
  rw [authVacuous_iff]
  intro n w hne
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨synced, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
      m1 w1 _ _ _ m2 w2 _ hv2 hst
    exfalso
    rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
    have hauth2 : (●V (DiscreteVal.mk (s, false, mon)) : MachineUR) ≼ₒ{m2} w2.1 :=
      (ORA.ordN_trans hauth (ORA.ordN_trans (ordN_of_inc ⟨wb, rfl⟩) hord_w2)).1
    exact auth_clash_world hne hv2 hauth2
  · rintro _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
      m1 w1 _ _ _ m2 w2 _ hv2 hst
    exfalso
    rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2.1 :=
      (ORA.ordN_trans hauth (ORA.ordN_trans (ordN_of_inc ⟨wb, rfl⟩) hord_w2)).1
    exact auth_clash_world hne hv2 hauth2
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
      m1 w1 _ _ _ m2 w2 _ hv2 hst
    exfalso
    rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2.1 :=
      (ORA.ordN_trans hauth (ORA.ordN_trans (ordN_of_inc ⟨wb, rfl⟩) hord_w2)).1
    exact auth_clash_world hne hv2 hauth2

/-- `bupd` on `MtIProp` absorbs cleanly into `liftTidUPred tid (ExecAtEffRaw onExit pc)`. -/
theorem bupd_liftTidUPred_execAtEffRaw
    (tid : Tid) (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) :
    iprop(|==> liftTidUPred tid (ExecAtEffRaw onExit pc)) ⊢
      liftTidUPred tid (ExecAtEffRaw onExit pc) := by
  intro n r hbupd
  rw [liftTidUPred_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨synced, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
      m1 w1 hle1 hv1 hcond m2 w2 hle2 hv2 hst
    let w1' : WorldUR := w1
    let w2' : WorldUR := w2
    have hv12 : ✓{m2} (projTidWorld tid r.val • (w1' • w2')) := by
      have h2 : ✓{m2} ((projTidWorld tid r.val • w1') • w2') := hv2
      rwa [← ORA.assoc] at h2
    have hauth2 : (●V (DiscreteVal.mk (s, false, mon)) : MachineUR) ≼ₒ{m2} w2'.1 := by
      rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
      exact (ORA.ordN_trans hauth (ORA.ordN_trans (ordN_of_inc ⟨wb, rfl⟩) hord_w2)).1
    have hw2_auth : (w1' • w2').1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, false, mon))) :=
      world_op_auth_eq_of_stateInterpOom hv12 hauth2
    have hle21 : m2 ≤ n := Nat.le_trans hle2 hle1
    obtain ⟨rf, hrf_v, hrf_proj⟩ :=
      exists_mt_frame_of_world_auth tid (ORA.validN_of_le hle21 r.property) hv12 hw2_auth
    obtain ⟨r', hr'_v, hr'_exec⟩ := hbupd m2 rf hle21 hrf_v
    rw [liftTidUPred_holds_iff] at hr'_exec
    have hv_r'12 : ✓{m2} ((projTidWorld tid r' • w1') • w2') := by
      have h1 : ✓{m2} (projTidWorld tid r' • (w1' • w2')) := by
        have h0 := projTidWorld_validN tid hr'_v
        rwa [projTidWorld_op, hrf_proj] at h0
      rwa [ORA.assoc] at h1
    have hv_r'1 : ✓{m2} (projTidWorld tid r' • w1') := ORA.validN_op_left hv_r'12
    have hsafe :=
      hr'_exec.1 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨synced, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        m2 w1' (Nat.le_refl m2) hv_r'1 hcond m2 w2' (Nat.le_refl m2) hv_r'12 hst
    obtain ⟨_, _, hphi⟩ :=
      hsafe m2 UORA.unit (Nat.le_refl m2) (by rw [ORA.comm, UORA.unit_left_id]; exact hv_r'12)
    intro k wf hlek hvwf
    exact ⟨(projTidWorld tid r.val • w1') • w2', hvwf, hphi⟩
  · rintro _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
      m1 w1 hle1 hv1 hcond m2 w2 hle2 hv2 hst
    let w1' : WorldUR := w1
    let w2' : WorldUR := w2
    have hv12 : ✓{m2} (projTidWorld tid r.val • (w1' • w2')) := by
      have h2 : ✓{m2} ((projTidWorld tid r.val • w1') • w2') := hv2
      rwa [← ORA.assoc] at h2
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2'.1 := by
      rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
      exact (ORA.ordN_trans hauth (ORA.ordN_trans (ordN_of_inc ⟨wb, rfl⟩) hord_w2)).1
    have hw2_auth : (w1' • w2').1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, true, mon))) :=
      world_op_auth_eq_of_stateInterpOom hv12 hauth2
    have hle21 : m2 ≤ n := Nat.le_trans hle2 hle1
    obtain ⟨rf, hrf_v, hrf_proj⟩ :=
      exists_mt_frame_of_world_auth tid (ORA.validN_of_le hle21 r.property) hv12 hw2_auth
    obtain ⟨r', hr'_v, hr'_exec⟩ := hbupd m2 rf hle21 hrf_v
    rw [liftTidUPred_holds_iff] at hr'_exec
    have hv_r'12 : ✓{m2} ((projTidWorld tid r' • w1') • w2') := by
      have h1 : ✓{m2} (projTidWorld tid r' • (w1' • w2')) := by
        have h0 := projTidWorld_validN tid hr'_v
        rwa [projTidWorld_op, hrf_proj] at h0
      rwa [ORA.assoc] at h1
    have hv_r'1 : ✓{m2} (projTidWorld tid r' • w1') := ORA.validN_op_left hv_r'12
    have hsafe :=
      hr'_exec.2.1 _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        m2 w1' (Nat.le_refl m2) hv_r'1 hcond m2 w2' (Nat.le_refl m2) hv_r'12 hst
    obtain ⟨_, _, hphi⟩ :=
      hsafe m2 UORA.unit (Nat.le_refl m2) (by rw [ORA.comm, UORA.unit_left_id]; exact hv_r'12)
    intro k wf hlek hvwf
    exact ⟨(projTidWorld tid r.val • w1') • w2', hvwf, hphi⟩
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
      m1 w1 hle1 hv1 hcond m2 w2 hle2 hv2 hst
    let w1' : WorldUR := w1
    let w2' : WorldUR := w2
    have hv12 : ✓{m2} (projTidWorld tid r.val • (w1' • w2')) := by
      have h2 : ✓{m2} ((projTidWorld tid r.val • w1') • w2') := hv2
      rwa [← ORA.assoc] at h2
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2'.1 := by
      rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
      exact (ORA.ordN_trans hauth (ORA.ordN_trans (ordN_of_inc ⟨wb, rfl⟩) hord_w2)).1
    have hw2_auth : (w1' • w2').1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, true, mon))) :=
      world_op_auth_eq_of_stateInterpOom hv12 hauth2
    have hle21 : m2 ≤ n := Nat.le_trans hle2 hle1
    obtain ⟨rf, hrf_v, hrf_proj⟩ :=
      exists_mt_frame_of_world_auth tid (ORA.validN_of_le hle21 r.property) hv12 hw2_auth
    obtain ⟨r', hr'_v, hr'_exec⟩ := hbupd m2 rf hle21 hrf_v
    rw [liftTidUPred_holds_iff] at hr'_exec
    have hv_r'12 : ✓{m2} ((projTidWorld tid r' • w1') • w2') := by
      have h1 : ✓{m2} (projTidWorld tid r' • (w1' • w2')) := by
        have h0 := projTidWorld_validN tid hr'_v
        rwa [projTidWorld_op, hrf_proj] at h0
      rwa [ORA.assoc] at h1
    have hv_r'1 : ✓{m2} (projTidWorld tid r' • w1') := ORA.validN_op_left hv_r'12
    have hsafe :=
      hr'_exec.2.2 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        m2 w1' (Nat.le_refl m2) hv_r'1 hcond m2 w2' (Nat.le_refl m2) hv_r'12 hst
    obtain ⟨_, _, hphi⟩ :=
      hsafe m2 UORA.unit (Nat.le_refl m2) (by rw [ORA.comm, UORA.unit_left_id]; exact hv_r'12)
    intro k wf hlek hvwf
    exact ⟨(projTidWorld tid r.val • w1') • w2', hvwf, hphi⟩

/-! ## 3. Unified Branch-1 (`SingleExecAt`) & Dual-Mode (`UnifiedExecAt`) Lifters -/

/-- Introduce `UnifiedExecAt onExit pc tid` by proving its total-correctness branch
    (under `ownMode .total` and `tid = mainTid`) and its concurrent branch (under `ownMode .conc`). -/
theorem unifiedExecAt_intro {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {tid : Tid}
    {P : MtIProp}
    (h1 : iprop(ownMode .total ∗ ⌜tid = mainTid⌝ ∗ P) ⊢ liftTidUPred mainTid (ExecAtRawArm64 onExit pc))
    (h2 : iprop(ownMode .conc ∗ P) ⊢ mtWp onExit tid ⊤ pc) :
    P ⊢ UnifiedExecAt onExit pc tid := by
  rw [unifiedExecAt_eq]
  refine Iris.BI.and_intro ?_ ?_
  · apply Iris.BI.wand_intro
    rw [singleExecAt_eq]
    apply Iris.BI.wand_intro
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans h1
  · apply Iris.BI.wand_intro
    rw [mtExecAt_eq]
    exact Iris.BI.sep_comm.mp.trans h2

/-- Lift any single-threaded `WorldUR` CPS reachability rule into the total-correctness branch
    of `UnifiedExecAt`. -/
theorem singleExecAt_of_world_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {tid : Tid}
    {P : Iris.UPred WorldUR} {post : BitVec 64 → Iris.UPred WorldUR}
    (hworld : iprop(P ∗ (∀ pc', post pc' -∗ ExecAtRawArm64 onExit pc')) ⊢ ExecAtRawArm64 onExit pc) :
    iprop(ownMode .total ∗ ⌜tid = mainTid⌝ ∗
          liftTidUPred tid P ∗
          (∀ pc', liftTidUPred tid (post pc') -∗ UnifiedExecAt onExit pc' tid)) ⊢
      liftTidUPred mainTid (ExecAtRawArm64 onExit pc) := by
  refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (mt_sep_pure_elim_l fun htid => ?_)
  subst htid
  have hcont :
      iprop(ownMode .total ∗
            (∀ pc', liftTidUPred mainTid (post pc') -∗ UnifiedExecAt onExit pc' mainTid)) ⊢
        liftTidUPred mainTid iprop(∀ pc', post pc' -∗ ExecAtRawArm64 onExit pc') := by
    refine (?_ : _ ⊢ iprop(∀ pc', liftTidUPred mainTid iprop(post pc' -∗ ExecAtRawArm64 onExit pc'))).trans
      (liftTidUPred_forall mainTid _).mpr
    refine Iris.BI.forall_intro fun pc' => ?_
    refine (?_ : _ ⊢ iprop(liftTidUPred mainTid (post pc') -∗ liftTidUPred mainTid (ExecAtRawArm64 onExit pc'))).trans
      (liftTidUPred_wand_of_authVacuous mainTid (post pc') (authVacuous_execAtRaw onExit pc'))
    apply Iris.BI.wand_intro
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono
      (Iris.BI.forall_elim (PROP := MtIProp) pc') .rfl).trans
      (Iris.BI.wand_elim .rfl))).trans ?_
    refine unifiedExecAt_to_singleExecAt.trans ?_
    rw [singleExecAt_eq]
    exact (mt_sep_pure_intro_r (rfl : mainTid = mainTid) .rfl).trans (Iris.BI.wand_elim .rfl)
  have hre :
      iprop(ownMode .total ∗ liftTidUPred mainTid P ∗
            (∀ pc', liftTidUPred mainTid (post pc') -∗ UnifiedExecAt onExit pc' mainTid)) ⊢
        iprop(liftTidUPred mainTid P ∗
              (ownMode .total ∗
               (∀ pc', liftTidUPred mainTid (post pc') -∗ UnifiedExecAt onExit pc' mainTid))) := by
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    exact Iris.BI.sep_assoc.mp
  exact hre.trans ((Iris.BI.sep_mono .rfl hcont).trans
    ((liftTidUPred_sep_of_sep mainTid _ _).trans (liftTidUPred_mono mainTid hworld)))

/-- Lift any `wpOneStep` rule into the concurrent `mtWp` branch with a `UnifiedExecAt` continuation. -/
theorem mtWp_of_wpOneStep_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {tid : Tid}
    {P : MtIProp} {post : BitVec 64 → MtIProp}
    (hstep : P ⊢ wpOneStep onExit tid ⊤ pc (fun opc => iprop(∃ pc', ⌜opc = some pc'⌝ ∗ post pc'))) :
    iprop(ownMode .conc ∗ P ∗ (∀ pc', post pc' -∗ UnifiedExecAt onExit pc' tid)) ⊢
      mtWp onExit tid ⊤ pc := by
  have hcont :
      iprop(ownMode .conc ∗ (∀ pc', post pc' -∗ UnifiedExecAt onExit pc' tid)) ⊢
        iprop(∀ opc : Option (BitVec 64),
          (∃ pc', ⌜opc = some pc'⌝ ∗ post pc') -∗
          match opc with | some pc' => mtWp onExit tid ⊤ pc' | none => emp) := by
    refine Iris.BI.forall_intro fun opc => ?_
    apply Iris.BI.wand_intro
    refine (Iris.BI.sep_exists_left (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun pc' => ?_)
    have hre1 :
        iprop((ownMode .conc ∗ (∀ pc', post pc' -∗ UnifiedExecAt onExit pc' tid)) ∗
              (⌜opc = some pc'⌝ ∗ post pc')) ⊢
          iprop(⌜opc = some pc'⌝ ∗
                (ownMode .conc ∗ ((∀ pc', post pc' -∗ UnifiedExecAt onExit pc' tid) ∗ post pc'))) := by
      refine Iris.BI.sep_comm.mp.trans ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp
    refine hre1.trans (mt_sep_pure_elim_l fun hopc => ?_)
    subst hopc
    dsimp only
    refine (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono
      (Iris.BI.forall_elim (PROP := MtIProp) pc') .rfl).trans
      (Iris.BI.wand_elim .rfl))).trans ?_
    rw [← mtExecAt_eq]
    exact unifiedExecAt_to_mtExecAt
  have hre :
      iprop(ownMode .conc ∗ P ∗ (∀ pc', post pc' -∗ UnifiedExecAt onExit pc' tid)) ⊢
        iprop(P ∗ (ownMode .conc ∗ (∀ pc', post pc' -∗ UnifiedExecAt onExit pc' tid))) :=
    Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
  exact hre.trans ((Iris.BI.sep_mono hstep hcont).trans wpOneStep_bind_mtWp)

/-- Combine a single-threaded `WorldUR` CPS reachability proof and a concurrent `wpOneStep` proof
    into a single dual-mode `UnifiedExecAt` reachability rule. -/
theorem unifiedReaches_of_world_and_wpOneStep {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {tid : Tid} {P : Iris.UPred WorldUR} {post : BitVec 64 → Iris.UPred WorldUR}
    (hworld : iprop(P ∗ (∀ pc', post pc' -∗ ExecAtRawArm64 onExit pc')) ⊢ ExecAtRawArm64 onExit pc)
    (hstep : liftTidUPred tid P ⊢
      wpOneStep onExit tid ⊤ pc (fun opc => iprop(∃ pc', ⌜opc = some pc'⌝ ∗ liftTidUPred tid (post pc')))) :
    iprop(liftTidUPred tid P ∗
          (∀ pc', liftTidUPred tid (post pc') -∗ UnifiedExecAt onExit pc' tid)) ⊢
      UnifiedExecAt onExit pc tid :=
  unifiedExecAt_intro (singleExecAt_of_world_reaches hworld) (mtWp_of_wpOneStep_reaches hstep)

private theorem bridge_single_steps_to_stepsN {prog : Program} {s1 s2 : State} (h : Steps prog s1 s2) :
    ∃ k : Nat, StepsNCore singleArm64Machine prog k s1 s2 := by
  induction h with
  | refl s => exact ⟨0, StepsNCore.zero (M := singleArm64Machine) s⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, StepsNCore.succ (M := singleArm64Machine) h1 hk⟩

private abbrev bridgeSingleOpLaws : MachineOpLaws singleArm64Machine where
  stepEffects := Arm64.stepEffects
  step_status_running := step_status_running
  steps_refl := fun s => .refl s
  steps_step := fun h1 h2 => .step h1 h2
  steps_to_stepsN := bridge_single_steps_to_stepsN
  stepsTrace_refl := fun s => .refl s
  stepsTrace_step := fun h1 h2 => .step h1 h2
  stepsTrace_ind := @fun _ P hrefl hstep _ _ _ h =>
    Arm64.StepsTrace.rec (motive := fun a b tr _ => P a b tr)
      hrefl (fun h1 h2 ih => hstep _ _ _ _ h1 h2 ih) h
  stepReachesTrace_here := fun h => .here h
  stepReachesTrace_step := fun hr hp hn => .step hr hp hn
  stepReachesTrace_ind := @fun _ _ P hhere hstep _ _ h =>
    Arm64.StepReachesTrace.rec (motive := fun s tr _ => P s tr)
      (fun hd => hhere _ _ hd) (fun hr hp hn ih => hstep _ _ hr hp hn ih) h

private abbrev bridgeSingleModelArch : LinuxModelArch singleArm64Machine MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  exclMonReady := arm64ExclMonReady Program.pureMem
  exclMonNext := arm64ExclMonNext Program.pureMem
  opLaws := bridgeSingleOpLaws
  step_exists_of_running := step_pureMem_exists_of_running

private theorem bridge_step_exec_rel_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQ : ∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hready : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ⌜arm64ExclMonReady Program.pureMem s mon⌝)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterpMon (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRawArm64 onExit nextPc)) ⊢
      ExecAtRawArm64 onExit pc := by
  have hfetch_of : ∀ (mon : Bool) (s : State), s.pc = pc →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
    intro mon s hpc
    refine assert_pure_l ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono (stateInterpMon_ownFrag_rel mon s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
    refine pure_sep_elim_l fun hrel_code => ?_
    apply Iris.BI.pure_intro
    exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hrel_code)
  exact @step_exec_rel_mon_raw_core _ _ _ bridgeSingleModelArch onExit pc
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQ
    (fun mon s hrun hpc => (hfetch_of mon s hpc).trans (pure_sep_elim_l fun hfetch => hready mon s hrun hpc hfetch))
    (fun mon s hrun hpc s' hmstep =>
      (hfetch_of mon s hpc).trans (pure_sep_elim_l fun hfetch => hstep mon s hrun hpc hfetch s' hmstep))

private theorem bridge_step_exec_rel_oom_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hready : ∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ⌜arm64ExclMonReady Program.pureMem s mon⌝)
    (hstep : ∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterpOomMon allowOom (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRawArm64 onExit nextPc)) ⊢
      ExecAtRawArm64 onExit pc := by
  have hfetch_of : ∀ (allowOom mon : Bool) (s : State), s.pc = pc →
      iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
        (StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
    intro allowOom mon s hpc
    refine assert_pure_l ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono (stateInterpOomMon_ownFrag_rel_va_sig allowOom mon s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
    refine pure_sep_elim_l fun ⟨_, _, hrel_code⟩ => ?_
    apply Iris.BI.pure_intro
    have hrel_strict : MachineRelProp s (fragCodeAt pc (leBytes32 word)) := by
      have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_code
      rwa [stripOom_of_neutral] at h
    exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hrel_strict)
  exact step_exec_rel_oom_mon_raw_core bridgeSingleModelArch
    (fun allowOom mon s hrun hpc => (hfetch_of allowOom mon s hpc).trans (pure_sep_elim_l fun hfetch => hready allowOom mon s hrun hpc hfetch))
    (fun allowOom mon s hrun hpc s' hmstep =>
      (hfetch_of allowOom mon s hpc).trans (pure_sep_elim_l fun hfetch => hstep allowOom mon s hrun hpc hfetch s' hmstep))

/-- Lift any single-threaded `RawStepAt4` transition contract for a non-MT-special instruction or
    syscall into both branches of `UnifiedExecAt` in one step. -/
theorem unifiedReaches_of_rawStepAt4 {onExit : ProcessOutcome → Prop} {tid : Tid}
    {pc : BitVec 64} {word : BitVec 32} {P Q : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Q]
    (hraw : RawStepAt4 word pc P Q)
    (hns_of_P : ∀ inst, Arm64.decode word = some inst →
      ∀ ms ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
        (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPred tid P) : MtIProp) ⊢
          ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts)⌝)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ∗
          (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid)) ⊢
      UnifiedExecAt onExit pc tid := by
  have hworld :
      iprop((ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗
            (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ Q) -∗ ExecAtRawArm64 onExit pc')) ⊢
        ExecAtRawArm64 onExit pc := by
    rcases hraw with ⟨halign, inst, hdec, hready, hstep⟩
    exact Iris.BI.sep_assoc.mp.trans (bridge_step_exec_rel_raw halign hdec hready hstep)
  have hstep_wp :
      iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
        wpOneStep onExit tid ⊤ pc (fun opc =>
          iprop(∃ pc', ⌜opc = some pc'⌝ ∗ (⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q))) := by
    refine (wpOneStep_of_rawStepAt4 hraw hns_of_P hQ_tp).trans (wpOneStep_mono fun opc => ?_)
    refine mt_sep_pure_elim_l fun hopc => ?_
    exact Iris.BI.exists_intro_trans (pc + 4#64) (mt_sep_pure_intro_l hopc (mt_sep_pure_intro_l rfl .rfl))
  refine unifiedExecAt_intro ?_ (mtWp_of_wpOneStep_reaches hstep_wp)
  have hpre :
      Iris.BI.BIBase.Entails (PROP := MtIProp)
        iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P)
        (liftTidUPred tid iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
    rw [← liftTidUPred_ownFrag tid (fragCodeAt pc (leBytes32 word))]
    exact liftTidUPred_sep_of_sep tid _ _
  have hpost_conv :
      iprop(∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid) ⊢
        iprop(∀ pc', liftTidUPred tid iprop(⌜pc' = pc + 4#64⌝ ∗ Q) -∗ UnifiedExecAt onExit pc' tid) :=
    Iris.BI.forall_mono fun pc' => Iris.BI.wand_mono (liftTidUPred_pure_sep tid _ _) .rfl
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpre hpost_conv))).trans
    (singleExecAt_of_world_reaches hworld)

/-- Direct specialization of `unifiedReaches_of_rawStepAt4` for any non-`SVC #0`,
    non-exclusive-store instruction. -/
theorem unifiedReaches_of_rawStepAt4_nonSvc {onExit : ProcessOutcome → Prop} {tid : Tid}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr} {P Q : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Q]
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hnot_stxr : isExclStoreInstr inst = false)
    (hraw : RawStepAt4 word pc P Q)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial))
    (hnot_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ∗
          (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid)) ⊢
      UnifiedExecAt onExit pc tid :=
  unifiedReaches_of_rawStepAt4 hraw (fun inst' hdec' _ _ _ _ _ => by
    rw [hdec] at hdec'; cases hdec'
    exact Iris.BI.pure_intro (by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨hnot_svc, hnot_stxr, hnot_dit, hnot_ldxr⟩)) hQ_tp

/-- Direct specialization of `unifiedReaches_of_rawStepAt4` for any non-MT-special `SVC #0`
    syscall whose precondition owns `ownFrag (fragRegs rb)` with `isMtSpecialSyscall rb.x8 = false`
    and `rb.x8 ≠ SYS_RT_SIGACTION`. -/
theorem unifiedReaches_of_rawStepAt4_svc {onExit : ProcessOutcome → Prop} {tid : Tid}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Q]
    (hraw : RawStepAt4 svc0Word pc P Q)
    (hregs : P ⊢ ownFrag (fragRegs rb))
    (hns : isMtSpecialSyscall rb.x8 = false)
    (hnot_rtsig : rb.x8 ≠ SYS_RT_SIGACTION)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗ liftTidUPred tid P) ∗
          (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid)) ⊢
      UnifiedExecAt onExit pc tid :=
  unifiedReaches_of_rawStepAt4 hraw (fun inst' hdec' ms ts hts _ _ => by
    rw [decode_svc0Word] at hdec'; cases hdec'
    have hdrop :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
                liftTidUPred tid P)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) := by
      rw [← liftTidUPred_ownFrag tid (fragRegs rb)]
      exact Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans (liftTidUPred_mono tid hregs))
    refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
    have hrb_single : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := hrb_single.1
    have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    rw [isNonMtSpecialInst_eq, isMtSpecialSvc_eq, hx8]
    have hbeq : (rb.x8 == SYS_RT_SIGACTION) = false := beq_false_of_ne hnot_rtsig
    exact Or.inr ⟨rfl, by rw [hns, hbeq]; rfl⟩) hQ_tp

/-- Specialize any `RawStepAt4Oom` transition contract to `allowOom = false` (`RawStepAt4`). -/
theorem rawStepAt4Oom_toStrict {word : BitVec 32} {pc : BitVec 64} {P Q : Iris.UPred WorldUR}
    (hraw : RawStepAt4Oom word pc P Q) : RawStepAt4 word pc P Q := by
  rcases hraw with ⟨halign, inst, hdec, hready, hstep⟩
  refine ⟨halign, inst, hdec, fun mon => hready false mon, fun mon s hrun hpc hfetch s' hmstep => ?_⟩
  refine (hstep false mon s hrun hpc hfetch s' hmstep).trans (Iris.BIUpdate.mono ?_)
  exact Iris.BI.or_elim (Iris.BI.pure_elim' fun ⟨hf, _⟩ => Bool.noConfusion hf) .rfl

/-- Lift any OOM-aware `RawStepAt4Oom` transition contract for a non-MT-special instruction or
    syscall into both branches of `UnifiedExecAt` in one step (`.total` uses `step_exec_rel_oom_raw`;
    `.conc` uses `rawStepAt4Oom_toStrict` + `wpOneStep_of_rawStepAt4`). -/
theorem unifiedReaches_of_rawStepAt4Oom {onExit : ProcessOutcome → Prop} {tid : Tid}
    {pc : BitVec 64} {word : BitVec 32} {P Q : Iris.UPred WorldUR}
    (hraw : RawStepAt4Oom word pc P Q)
    (hns_of_P : ∀ inst, Arm64.decode word = some inst →
      ∀ ms ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
        (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPred tid P) : MtIProp) ⊢
          ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts)⌝)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ∗
          (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid)) ⊢
      UnifiedExecAt onExit pc tid := by
  have hworld :
      iprop((ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗
            (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ Q) -∗ ExecAtRawArm64 onExit pc')) ⊢
        ExecAtRawArm64 onExit pc := by
    rcases hraw with ⟨halign, inst, hdec, hready, hstep⟩
    exact Iris.BI.sep_assoc.mp.trans (bridge_step_exec_rel_oom_raw halign hdec hready hstep)
  have hstep_wp :
      iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
        wpOneStep onExit tid ⊤ pc (fun opc =>
          iprop(∃ pc', ⌜opc = some pc'⌝ ∗ (⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q))) := by
    refine (wpOneStep_of_rawStepAt4 (rawStepAt4Oom_toStrict hraw) hns_of_P hQ_tp).trans
      (wpOneStep_mono fun opc => ?_)
    refine mt_sep_pure_elim_l fun hopc => ?_
    exact Iris.BI.exists_intro_trans (pc + 4#64) (mt_sep_pure_intro_l hopc (mt_sep_pure_intro_l rfl .rfl))
  refine unifiedExecAt_intro ?_ (mtWp_of_wpOneStep_reaches hstep_wp)
  have hpre :
      Iris.BI.BIBase.Entails (PROP := MtIProp)
        iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P)
        (liftTidUPred tid iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
    rw [← liftTidUPred_ownFrag tid (fragCodeAt pc (leBytes32 word))]
    exact liftTidUPred_sep_of_sep tid _ _
  have hpost_conv :
      iprop(∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid) ⊢
        iprop(∀ pc', liftTidUPred tid iprop(⌜pc' = pc + 4#64⌝ ∗ Q) -∗ UnifiedExecAt onExit pc' tid) :=
    Iris.BI.forall_mono fun pc' => Iris.BI.wand_mono (liftTidUPred_pure_sep tid _ _) .rfl
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpre hpost_conv))).trans
    (singleExecAt_of_world_reaches hworld)

/-- Direct specialization of `unifiedReaches_of_rawStepAt4Oom` for any non-MT-special `SVC #0`
    syscall whose precondition owns `ownFrag (fragRegs rb)` with `isMtSpecialSyscall rb.x8 = false`
    and `rb.x8 ≠ SYS_RT_SIGACTION`. -/
theorem unifiedReaches_of_rawStepAt4Oom_svc {onExit : ProcessOutcome → Prop} {tid : Tid}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : Iris.UPred WorldUR}
    (hraw : RawStepAt4Oom svc0Word pc P Q)
    (hregs : P ⊢ ownFrag (fragRegs rb))
    (hns : isMtSpecialSyscall rb.x8 = false)
    (hnot_rtsig : rb.x8 ≠ SYS_RT_SIGACTION)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial)) :
    iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗ liftTidUPred tid P) ∗
          (∀ pc', iprop(⌜pc' = pc + 4#64⌝ ∗ liftTidUPred tid Q) -∗ UnifiedExecAt onExit pc' tid)) ⊢
      UnifiedExecAt onExit pc tid :=
  unifiedReaches_of_rawStepAt4Oom hraw (fun inst' hdec' ms ts hts _ _ => by
    rw [decode_svc0Word] at hdec'; cases hdec'
    have hdrop :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
                liftTidUPred tid P)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) := by
      rw [← liftTidUPred_ownFrag tid (fragRegs rb)]
      exact Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans (liftTidUPred_mono tid hregs))
    refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
    have hrb_single : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := hrb_single.1
    have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    rw [isNonMtSpecialInst_eq, isMtSpecialSvc_eq, hx8]
    have hbeq : (rb.x8 == SYS_RT_SIGACTION) = false := beq_false_of_ne hnot_rtsig
    exact Or.inr ⟨rfl, by rw [hns, hbeq]; rfl⟩) hQ_tp

/-- `wpOneStep` absorbs a basic update `|==>` in its postcondition. -/
theorem wpOneStep_bupd_post {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} :
    wpOneStep onExit tid E pc (fun opc => iprop(|==> Post opc)) ⊢
      wpOneStep onExit tid E pc Post :=
  (fupd_intro.trans (fupd_mono (wpOneStep_mono fun _ => bupd_fupd (E := E)))).trans wpOneStep_fupd_open

/-- `wpOneStep` absorbs a leading basic update `|==>`. -/
theorem bupd_wpOneStep {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} :
    iprop(|==> wpOneStep onExit tid E pc Post) ⊢ wpOneStep onExit tid E pc Post :=
  (bupd_fupd (E := E)).trans fupd_wpOneStep

/-- Frame-preserving materialization of `fragPtsToUninit addr len` into `fragPtsTo addr (.own 1) bs`
    reading the current memory bytes of `ms`. -/
private theorem ownMtStateAuth_materialize_uninit (tid : Tid) (ms : GhostMtState)
    (addr : BitVec 64) (len : Nat) :
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => ms.shared.mem.read8 (addr + BitVec.ofNat 64 i.val)
    (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragPtsToUninit addr len))) : MtIProp) ⊢
      |==> iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs))) := by
  intro bs
  have hbs_len : bs.length = len := List.length_ofFn
  refine (assert_pure_mt (ownMtStateAuth_frag_agree ms _)).trans ?_
  refine mt_sep_pure_elim_l fun ⟨hva, hsig, _⟩ => ?_
  refine ownMtStateAuth_frag_update hva hsig (fun f_frame _ _ hrel => ?_)
    (hhw' := fun f_frame _ hhw => mtHwMonRel_conc_preserved_swap
      (fun t => by simp [atTid, toThreadCpu])
      (fun t => by simp [atTid, toThreadCpu])
      rfl rfl rfl rfl (exclMonPreservedOrCleared_refl ms) hhw)
    (hdit := fun f_frame hdit t hne => by
      have h1 : ((atTid tid (fragPtsToUninit addr len)).threads t).dit = none := by dsimp only [atTid]; split <;> rfl
      have h2 : ((atTid tid (fragPtsTo addr (.own 1) bs)).threads t).dit = none := by dsimp only [atTid]; split <;> rfl
      have heq : ((atTid tid (fragPtsTo addr (.own 1) bs) • f_frame).threads t).dit =
          ((atTid tid (fragPtsToUninit addr len) • f_frame).threads t).dit := by
        change ((atTid tid _).threads t).dit • (f_frame.threads t).dit =
          ((atTid tid _).threads t).dit • (f_frame.threads t).dit
        rw [h1, h2]
      rw [heq] at hne ⊢
      exact hdit t hne)
  have hsh_ff : SharedLinuxOnly f_frame.linux := sharedLinuxOnly_mono_r hrel.2.1
  have hsh_new : SharedLinuxOnly (atTid tid (fragPtsTo addr (.own 1) bs) • f_frame).linux :=
    sharedLinuxOnly_op (toLinuxShared_sharedOnly _) hsh_ff
  have hcpu_u : toThreadCpu (fragPtsToUninit addr len) = {} := rfl
  have hcpu_p : toThreadCpu (fragPtsTo addr (.own 1) bs) = {} := rfl
  have hthreads : ∀ t, (atTid tid (fragPtsTo addr (.own 1) bs) • f_frame).threads t =
      (atTid tid (fragPtsToUninit addr len) • f_frame).threads t := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, hcpu_u, hcpu_p]
  refine ⟨fun t hne => ?_, hsh_new, ?_, hrel.2.2.2⟩
  · rw [hthreads] at hne ⊢
    exact hrel.1 t hne
  · rcases hrel.2.2.1 with ⟨hr_d, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se,
      hr_fs, hr_vas, hr_sa, hr_sas, hr_sm, hr_sp⟩
    refine ⟨?_, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se,
      hr_fs, hr_vas, hr_sa, hr_sas, hr_sm, hr_sp⟩
    by_cases hlen : len ≤ 2 ^ 64
    · have hbs64 : bs.length ≤ 2 ^ 64 := by omega
      intro a c hc
      change (fragPtsTo addr (.own 1) bs).dataMem a • f_frame.linux.dataMem a = some c at hc
      by_cases hidx : (a - addr).toNat < bs.length
      · have hidx_len : (a - addr).toNat < len := by omega
        have hfu : (fragPtsToUninit addr len).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
          simp only [fragPtsToUninit, hlen, hidx_len, ↓reduceIte]
        have hframe := dataCellRel_op_uninit_frame_none (m := ms.shared.mem) (a := a)
          (fc := f_frame.linux.dataMem a) fun c0 hc0 => hr_d a c0 (by
            change (fragPtsToUninit addr len).dataMem a • f_frame.linux.dataMem a = some c0
            rw [hfu]; exact hc0)
        obtain ⟨hbf_none, hperm_rw, hnlf⟩ := hframe
        have hfp : (fragPtsTo addr (.own 1) bs).dataMem a =
            some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
          simp only [fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hfp, hbf_none] at hc
        injection hc with hc_eq; subst hc_eq
        have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        have hget : bs[(a - addr).toNat]'hidx = ms.shared.mem.read8 a := by
          dsimp only [bs]; rw [List.getElem_ofFn]; dsimp only; rw [ha_eq]
        exact ⟨Iris.DFrac.valid_own_one, bs[(a - addr).toNat]'hidx, rfl, hnlf, hget.symm, hperm_rw⟩
      · have hidx_len : ¬ (a - addr).toNat < len := by omega
        have hfu : (fragPtsToUninit addr len).dataMem a = none := by
          simp only [fragPtsToUninit, hlen, hidx_len, ↓reduceIte]
        have hfp : (fragPtsTo addr (.own 1) bs).dataMem a = none := by
          simp only [fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hfp] at hc
        apply hr_d a c
        change (fragPtsToUninit addr len).dataMem a • f_frame.linux.dataMem a = some c
        rw [hfu]; exact hc
    · exfalso
      have hd0 : (fragPtsToUninit addr len).dataMem 0#64 = some .invalid := by
        simp [fragPtsToUninit, hlen]
      have hbad : (atTid tid (fragPtsToUninit addr len) • f_frame).linux.dataMem 0#64 =
          some .invalid := by
        change (fragPtsToUninit addr len).dataMem 0#64 • f_frame.linux.dataMem 0#64 = some .invalid
        rw [hd0]
        cases f_frame.linux.dataMem 0#64 <;> rfl
      exact hr_d 0#64 .invalid hbad

/-- Materialize `fragPtsToUninit addr len` into `fragPtsTo addr (.own 1) bs` (`bs.length = len`)
    at the start of any `wpOneStepMt` proof. -/
theorem wpOneStepMt_materialize_uninit {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : ThreadNextU → MtIProp} {R : MtIProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)) ∗ R) ⊢ wpOneStepMt onExit tid E pc Post) :
    iprop(ownMtFrag (atTid tid (fragPtsToUninit addr len)) ∗ R) ⊢ wpOneStepMt onExit tid E pc Post := by
  refine wpOneStepMt_bupd_state fun ms => ?_
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => ms.shared.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine (Iris.BI.sep_mono (ownMtStateAuth_materialize_uninit tid ms addr len) .rfl).trans ?_
  refine Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (h bs hbs_len))

/-- Materialize `fragPtsToUninit addr len` into `fragPtsTo addr (.own 1) bs` (`bs.length = len`)
    at the start of any `wpOneStep` proof. -/
theorem wpOneStep_materialize_uninit {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} {R : MtIProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)) ∗ R) ⊢ wpOneStep onExit tid E pc Post) :
    iprop(ownMtFrag (atTid tid (fragPtsToUninit addr len)) ∗ R) ⊢ wpOneStep onExit tid E pc Post := by
  have heq : wpOneStep onExit tid E pc Post =
      wpOneStepMt onExit tid E pc (fun tn => match tn with
        | .done => Post none
        | .runnable pc' => Post (some pc')
        | .blocked _ _ => iprop(⌜False⌝)) := by rw [wpOneStep_eq]; rfl
  rw [heq]
  exact wpOneStepMt_materialize_uninit addr len fun bs hbs => heq ▸ h bs hbs

/-- Materialize `fragPtsToUninit addr len` into `fragPtsTo addr (.own 1) bs` (`bs.length = len`)
    at the start of any `mtWp` proof. -/
theorem mtWp_materialize_uninit {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {R : MtIProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)) ∗ R) ⊢ mtWp onExit tid E pc) :
    iprop(ownMtFrag (atTid tid (fragPtsToUninit addr len)) ∗ R) ⊢ mtWp onExit tid E pc := by
  refine mtWp_bupd_state fun ms => ?_
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => ms.shared.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs : bs.length = len := List.length_ofFn
  have h1 := ownMtStateAuth_materialize_uninit tid ms addr len
  refine Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono h1 .rfl).trans (Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_)))
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (h bs hbs))

/-- Materialize `fragPtsToUninit addr len` into `fragPtsTo addr (.own 1) bs` (`bs.length = len`)
    at the start of a `UnifiedExecAt` proof over a lifted `WorldUR` frame `P`. -/
theorem unifiedExecAt_materialize_uninit {onExit : ProcessOutcome → Prop} {tid : Tid}
    {pc : BitVec 64} {P : Iris.UPred WorldUR} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      liftTidUPred tid iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢
        UnifiedExecAt onExit pc tid) :
    iprop(ownMtFrag (atTid tid (fragPtsToUninit addr len)) ∗ liftTidUPred tid P) ⊢
      UnifiedExecAt onExit pc tid := by
  refine unifiedExecAt_intro ?_ ?_
  · refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (mt_sep_pure_elim_l fun htid => ?_)
    subst htid
    have hpre :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMode .total ∗
                ownMtFrag (atTid mainTid (fragPtsToUninit addr len)) ∗ liftTidUPred mainTid P)
          (liftTidUPred mainTid iprop(ownFrag (fragPtsToUninit addr len) ∗ P)) := by
      rw [← liftTidUPred_ownFrag mainTid (fragPtsToUninit addr len)]
      exact Iris.BI.sep_elim_right.trans (liftTidUPred_sep_of_sep mainTid _ _)
    have hsingle :
        iprop(ownFrag (fragPtsToUninit addr len) ∗ P) ⊢ ExecAtRawArm64 onExit pc :=
      execAtRawCore_materialize_uninit bridgeSingleModelArch addr len fun bs hbs =>
        mtIProp_to_world_execAtRaw (Iris.BI.sep_elim_right.trans (h bs hbs))
    exact hpre.trans (liftTidUPred_mono mainTid hsingle)
  · refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine mtWp_materialize_uninit addr len fun bs hbs => ?_
    have hre :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)) ∗ ownMode .conc ∗ liftTidUPred tid P)
          iprop(ownMode .conc ∗ liftTidUPred tid iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P)) := by
      have h1 :
          Iris.BI.BIBase.Entails (PROP := MtIProp)
            iprop(ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)) ∗ ownMode .conc ∗ liftTidUPred tid P)
            iprop(ownMode .conc ∗ (ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)) ∗ liftTidUPred tid P)) :=
        Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      rw [← liftTidUPred_ownFrag tid (fragPtsTo addr (.own 1) bs)]
      exact liftTidUPred_sep_of_sep tid _ _
    rw [← mtExecAt_eq]
    exact hre.trans ((Iris.BI.sep_mono .rfl (h bs hbs)).trans unifiedExecAt_to_mtExecAt)

/-! ## 4. Core `wpOneStep` Instruction, Syscall, & Uninit-STXR Rules -/

private theorem hwMonRel_regs_update {s s' : State} {b b' bf : MachineFrag}
    (hb : b.hwMon = { exclMonAddr := some (.excl ⟨none⟩) })
    (hb' : b'.hwMon = { exclMonAddr := some (.excl ⟨none⟩) })
    (hzva : s'.zvaGranule = s.zvaGranule)
    (hcl : s'.cacheLine = s.cacheLine)
    (hr : HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon))
    (hcpu : s'.cpu = s.cpu := by rfl) :
    HwMonRel arm64LinuxCpuView s' (b'.hwMon • bf.hwMon) := by
  have h1 := hr.1
  rw [hb] at h1
  obtain ⟨hbf_none, _⟩ := exclMonAddrRel_op_some_frame_none h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb']
    change ExclMonAddrRel (arm64LinuxCpuView.stateExclMon s')
      (ORA.op (some (Iris.Excl.excl ⟨none⟩)) bf.hwMon.exclMonAddr)
    rw [hbf_none]; trivial
  · intro ag hag
    rw [hb'] at hag
    have hag' : (b.hwMon • bf.hwMon).zvaGranule = some ag := by rw [hb]; exact hag
    have hres := hr.2.1 ag hag'
    change ag = Iris.toAgree ⟨s'.zvaGranule⟩
    rw [hzva]; exact hres
  · intro ag hag
    rw [hb'] at hag
    have hag' : (b.hwMon • bf.hwMon).cacheLine = some ag := by rw [hb]; exact hag
    have hres := hr.2.2.1 ag hag'
    change ag = Iris.toAgree ⟨s'.cacheLine⟩
    rw [hcl]; exact hres
  · intro ag hag
    rw [hb'] at hag
    have hag' : (b.hwMon • bf.hwMon).cpuBits = some ag := by rw [hb]; exact hag
    have hres := hr.2.2.2 ag hag'
    change ag = Iris.toAgree ⟨cpuProfileToBits s'.cpu⟩
    rw [hcpu]; exact hres

/-- Any instruction whose `execInstPure` preserves `status = .Running` and `exclFails = [true]`
    from a state with an active exclusive monitor cannot be an exclusive store (`STXR*`/`STXP*`). -/
theorem not_isExclStoreInstr_of_exclFails_preserved {inst : Instr} {s : State}
    (hrun : (execInstPure inst { s with exclFails := [true] }).status = .Running)
    (hexcl : (execInstPure inst { s with exclFails := [true] }).exclFails = [true])
    (hmon : s.exclMon.isSome = true := by first | assumption | rfl) :
    isExclStoreInstr inst = false := by
  rw [isExclStoreInstr_eq]
  cases inst with
  | stxr sz rel rs rn rt =>
    exfalso
    let s1 : State := { s with exclFails := [true] }
    change (execInstPure (.stxr sz rel rs rn rt) s1).status = .Running at hrun
    change (execInstPure (.stxr sz rel rs rn rt) s1).exclFails = [true] at hexcl
    dsimp only [execInstPure] at hrun hexcl
    by_cases h1 : (!checkRegSPAligned s1 rn) = true
    · simp only [h1, ↓reduceIte] at hrun; cases hrun
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
      by_cases h2 : (!sz.isAligned (s1.untagDataAddr (s1.readReg64 rn))) = true
      · simp only [h2, ↓reduceIte] at hrun; cases hrun
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
        by_cases h3 : (!s1.mem.canWrite (s1.untagDataAddr (s1.readReg64 rn)) sz.bytes) = true
        · simp only [h3, ↓reduceIte] at hrun; cases hrun
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
          cases hm : s.exclMon with
          | none => simp [hm] at hmon
          | some mon =>
            have hm1 : s1.exclMon = some mon := hm
            rw [hm1] at hrun hexcl
            dsimp only at hrun hexcl
            by_cases hmis : (mon.addr != s1.untagDataAddr (s1.readReg64 rn) || mon.size != sz.bytes) = true
            · simp only [hmis, ↓reduceIte] at hrun; cases hrun
            · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at hexcl
              have hwf : s1.exclWillFail = true := rfl
              simp only [hwf, ↓reduceIte] at hexcl
              have he : (((s1.stepExclOracle.clearExclMon).writeReg .W32 rs 1#64).advancePC).exclFails = [] := by
                cases rs <;> rfl
              rw [he] at hexcl; cases hexcl
  | stxp sz rel rs rn rt rt2 =>
    exfalso
    let s1 : State := { s with exclFails := [true] }
    change (execInstPure (.stxp sz rel rs rn rt rt2) s1).status = .Running at hrun
    change (execInstPure (.stxp sz rel rs rn rt rt2) s1).exclFails = [true] at hexcl
    dsimp only [execInstPure] at hrun hexcl
    by_cases h1 : (!checkRegSPAligned s1 rn) = true
    · simp only [h1, ↓reduceIte] at hrun; cases hrun
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
      by_cases h2 : ((s1.untagDataAddr (s1.readReg64 rn) &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true
      · simp only [h2, ↓reduceIte] at hrun; cases hrun
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
        by_cases h3 : (!s1.mem.canWrite (s1.untagDataAddr (s1.readReg64 rn)) (2 * sz.bytes)) = true
        · simp only [h3, ↓reduceIte] at hrun; cases hrun
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
          cases hm : s.exclMon with
          | none => simp [hm] at hmon
          | some mon =>
            have hm1 : s1.exclMon = some mon := hm
            rw [hm1] at hrun hexcl
            dsimp only at hrun hexcl
            by_cases hmis : (mon.addr != s1.untagDataAddr (s1.readReg64 rn) || mon.size != 2 * sz.bytes) = true
            · simp only [hmis, ↓reduceIte] at hrun; cases hrun
            · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at hexcl
              have hwf : s1.exclWillFail = true := rfl
              simp only [hwf, ↓reduceIte] at hexcl
              have he : (((s1.stepExclOracle.clearExclMon).writeReg .W32 rs 1#64).advancePC).exclFails = [] := by
                cases rs <;> rfl
              rw [he] at hexcl; cases hexcl
  | _ => rfl

/-- Collapse the `∃ pc', ⌜opc = some pc'⌝ ∗ liftTidUPred tid (⌜pc' = nextPc⌝ ∗ Q)` postcondition
    returned by `wpOneStep_of_world_step` into `⌜opc = some nextPc⌝ ∗ liftTidUPred tid Q`. -/
private theorem wpOneStep_collapse_nextPc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {Q : Iris.UPred WorldUR} :
    wpOneStep onExit tid E pc (fun opc =>
      iprop(∃ pc', ⌜opc = some pc'⌝ ∗ liftTidUPred tid iprop(⌜pc' = nextPc⌝ ∗ Q))) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(⌜opc = some nextPc⌝ ∗ liftTidUPred tid Q)) := by
  refine wpOneStep_mono fun opc => ?_
  refine Iris.BI.exists_elim fun pc' => mt_sep_pure_elim_l fun hopc => ?_
  refine (liftTidUPred_pure_sep tid _ _).trans (mt_sep_pure_elim_l fun hpc' => ?_)
  subst hpc'
  exact mt_sep_pure_intro_l hopc .rfl

private theorem wpOneStep_collapse_nextPc_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {Q : Iris.UPred WorldUR} :
    wpOneStep onExit tid E pc (fun opc =>
      iprop(Iris.LaterCredits.lc 1 ∗ ∃ pc', ⌜opc = some pc'⌝ ∗ liftTidUPred tid iprop(⌜pc' = nextPc⌝ ∗ Q))) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗ liftTidUPred tid Q)) := by
  refine wpOneStep_mono fun opc => Iris.BI.sep_mono .rfl ?_
  refine Iris.BI.exists_elim fun pc' => mt_sep_pure_elim_l fun hopc => ?_
  refine (liftTidUPred_pure_sep tid _ _).trans (mt_sep_pure_elim_l fun hpc' => ?_)
  subst hpc'
  exact mt_sep_pure_intro_l hopc .rfl

/-- Pure/branching register-only instruction step in `wpOneStep` at arbitrary mask `E`,
    exposing `s.fpcr = 0#32` and minting `£ 1`. -/
theorem wpOneStep_pure_instr_inv_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.fpcr = 0#32 →
      let s' := execInstPure inst s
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗ ownMtFrag (atTid tid (fragRegs rb')))) := by
  rw [← liftTidUPred_ownFrag tid (fragRegs rb), ← liftTidUPred_ownFrag tid (fragRegs rb')]
  refine (wpOneStep_of_world_step_lc (onExit := onExit) (tid := tid) (E := E)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb')))
    halign hdec ?_ ?_ (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
      (worldNoTpidrOwn_ownFrag (by trivial)))).trans wpOneStep_collapse_nextPc_lc
  · intro ms ts hts hrun hpc
    have hdrop :
        iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              liftTidUPred tid (ownFrag (fragRegs rb))) ⊢
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb))) := by
      rw [liftTidUPred_ownFrag]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine (hdrop.trans (Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
      (Iris.BI.sep_elim_left.trans (ownMtStateAuth_fpcrInv ms)))).trans ?_
    refine Iris.BI.pure_elim_left fun ⟨_, _, hrel⟩ => Iris.BI.pure_mono fun hfpcr_mt => ?_
    have hrb_single : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := hrb_single.1
    have hfpcr_s : (ms.toThreadSingle ts).fpcr = 0#32 := mtFpcrInv_toThreadSingle hfpcr_mt hts
    have hev := heval { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩, exclFails := [true] } hrun hpc hrb hfpcr_s
    have hnot_stxr : isExclStoreInstr inst = false :=
      not_isExclStoreInstr_of_exclFails_preserved
        (s := { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩ })
        hev.1 hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨h_not_svc, hnot_stxr, h_not_dit, hnot_ldxr⟩,
      step_pureMem_exists_of_running hrun⟩
  · intro s hrun hpc hfetch s' hmstep
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_pendingMovprfx s (fragRegs rb))).trans (pure_sep_elim_l fun hmov => ?_)
    have hs'_eq : s' = execInstPure inst s := step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep hdet
    subst hs'_eq
    refine (assert_pure_l ((stateInterp_ownFrag_rel s (fragRegs rb)).trans
      (Iris.BI.pure_mono fun hr => hr.1))).trans (pure_sep_elim_l fun hrb => ?_)
    refine (assert_pure_l (stateInterp_ownFrag_inv s (fragRegs rb))).trans (pure_sep_elim_l fun hfpcr => ?_)
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl'⟩ := heval s hrun hpc hrb hfpcr
    refine (stateInterp_ownFrag_bupd_update (fun bf hrel =>
      machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
        hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq]))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun _ hr => hwMonRel_regs_update rfl rfl (execInstPure_zvaGranule inst s)
        (execInstPure_cacheLine inst s) hr (hcpu := execInstPure_cpu inst s))).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    exact pure_sep_intro_l ⟨hst', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Pure/branching register-only instruction step in `wpOneStep` at arbitrary mask `E`,
    exposing `s.fpcr = 0#32`. -/
theorem wpOneStep_pure_instr_inv {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.fpcr = 0#32 →
      let s' := execInstPure inst s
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗ ownMtFrag (atTid tid (fragRegs rb')))) :=
  (wpOneStep_pure_instr_inv_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Pure/branching register-only instruction step in `wpOneStep` at arbitrary mask `E`, minting `£ 1`. -/
theorem wpOneStep_pure_instr_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗ ownMtFrag (atTid tid (fragRegs rb')))) :=
  wpOneStep_pure_instr_inv_lc halign hdec (fun s hrun hpc hrb _ => heval s hrun hpc hrb)
    h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr

/-- Pure/branching register-only instruction step in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_pure_instr {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗ ownMtFrag (atTid tid (fragRegs rb')))) :=
  (wpOneStep_pure_instr_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Memory load instruction step in `wpOneStep` at arbitrary mask `E` over `fragPtsTo ea dq bs`
    for any fraction `dq : Iris.DFrac`, minting `£ 1`. -/
theorem wpOneStep_mem_read_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs)))) := by
  have hpre_eq :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsTo ea dq bs))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
    rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
  have hpost_eq :
      (iprop(ownMtFrag (atTid tid (fragRegs rb')) ∗ ownMtFrag (atTid tid (fragPtsTo ea dq bs))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs rb' • fragPtsTo ea dq bs)) := by
    rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
  rw [hpre_eq, hpost_eq]
  refine (wpOneStep_of_world_step_lc (onExit := onExit) (tid := tid) (E := E)
    (P := ownFrag (fragRegs rb • fragPtsTo ea dq bs))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb' • fragPtsTo ea dq bs)))
    halign hdec ?_ ?_ (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
      (worldNoTpidrOwn_ownFrag (by trivial)))).trans wpOneStep_collapse_nextPc_lc
  · intro ms ts hts hrun hpc
    have hdrop :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                liftTidUPred tid (ownFrag (fragRegs rb • fragPtsTo ea dq bs)))
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb • fragPtsTo ea dq bs))) := by
      rw [liftTidUPred_ownFrag]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
    have hrel0 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb • fragPtsTo ea dq bs) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [ORA.comm]; exact hrel0
    obtain ⟨_, hcr, hreadBytes, hread8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    have hev := heval { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩, exclFails := [true] } hrun hpc hrb hcr hreadBytes hread8
    have hnot_stxr : isExclStoreInstr inst = false :=
      not_isExclStoreInstr_of_exclFails_preserved
        (s := { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩ })
        hev.1 hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨h_not_svc, hnot_stxr, h_not_dit, hnot_ldxr⟩,
      step_pureMem_exists_of_running hrun⟩
  · intro s hrun hpc hfetch s' hmstep
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
              ownFrag (fragRegs rb • fragPtsTo ea dq bs)) ⊢
          iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_pendingMovprfx s _)).trans (pure_sep_elim_l fun hmov => ?_)
    have hs'_eq : s' = execInstPure inst s := step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep hdet
    subst hs'_eq
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [ORA.comm]; exact hrel0
    obtain ⟨_, hcr, hreadBytes, hread8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl'⟩ := heval s hrun hpc hrb hcr hreadBytes hread8
    refine (stateInterp_ownFrag_bupd_update
      (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegs rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq]))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun _ hr => hwMonRel_regs_update rfl rfl (execInstPure_zvaGranule inst s)
        (execInstPure_cacheLine inst s) hr (hcpu := execInstPure_cpu inst s))).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    exact pure_sep_intro_l ⟨hst', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Memory load instruction step in `wpOneStep` at arbitrary mask `E` over `fragPtsTo ea dq bs`
    for any fraction `dq : Iris.DFrac`. -/
theorem wpOneStep_mem_read {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true → s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs)))) :=
  (wpOneStep_mem_read_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Memory store instruction step onto uninitialized writable bytes `fragPtsToUninit ea newBs.length`
    in `wpOneStep` at arbitrary mask `E`, minting `£ 1`. -/
theorem wpOneStep_mem_write_uninit_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsToUninit ea newBs.length))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)))) := by
  have hpre_eq :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragPtsToUninit ea newBs.length))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) := by
    rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
  have hpost_eq :
      (iprop(ownMtFrag (atTid tid (fragRegs rb')) ∗ ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs rb' • fragPtsTo ea (.own 1) newBs)) := by
    rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
  rw [hpre_eq, hpost_eq]
  refine (wpOneStep_of_world_step_lc (onExit := onExit) (tid := tid) (E := E)
    (P := ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb' • fragPtsTo ea (.own 1) newBs)))
    halign hdec ?_ ?_ (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
      (worldNoTpidrOwn_ownFrag (by trivial)))).trans wpOneStep_collapse_nextPc_lc
  · intro ms ts hts hrun hpc
    have hdrop :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                liftTidUPred tid (ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)))
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb • fragPtsToUninit ea newBs.length))) := by
      rw [liftTidUPred_ownFrag]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
    have hrel0 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb • fragPtsToUninit ea newBs.length) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_u : MachineRelProp (ms.toThreadSingle ts) (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_u
    have hev := heval { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩, exclFails := [true] } hrun hpc hrb hcw
    have hnot_stxr : isExclStoreInstr inst = false :=
      not_isExclStoreInstr_of_exclFails_preserved
        (s := { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩ })
        hev.1 hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨h_not_svc, hnot_stxr, h_not_dit, hnot_ldxr⟩,
      step_pureMem_exists_of_running hrun⟩
  · intro s hrun hpc hfetch s' hmstep
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
              ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) ⊢
          iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_pendingMovprfx s _)).trans (pure_sep_elim_l fun hmov => ?_)
    have hs'_eq : s' = execInstPure inst s := step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep hdet
    subst hs'_eq
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl'⟩ := heval s hrun hpc hrb hcw
    refine (stateInterp_ownFrag_bupd_update
      (b := fragRegs rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegs rb • bf)) := by
          have heq : (fragRegs rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegs rb • bf) := by
            rw [ORA.comm (x := fragRegs rb) (y := fragPtsToUninit ea newBs.length), ← ORA.assoc]
          rw [← heq]; exact hrel
        have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
            (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
          have heq : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
              fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by
            rw [ORA.assoc, ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegs rb), ← ORA.assoc]
          rw [← heq]; exact hstep1
        have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          (s' := execInstPure inst s) (rb := rb) (rb' := rb')
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1' hsm' hsp'
          (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq]; rfl)
        rw [← ORA.assoc]; exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun _ hr => hwMonRel_regs_update rfl rfl (execInstPure_zvaGranule inst s)
        (execInstPure_cacheLine inst s) hr (hcpu := execInstPure_cpu inst s))).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    exact pure_sep_intro_l ⟨hst', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Memory store instruction step onto uninitialized writable bytes `fragPtsToUninit ea newBs.length`
    in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_mem_write_uninit {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsToUninit ea newBs.length))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)))) :=
  (wpOneStep_mem_write_uninit_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Memory store instruction step overwriting initialized writable bytes `fragPtsTo ea (.own 1) oldBs`
    in `wpOneStep` at arbitrary mask `E`, minting `£ 1`. -/
theorem wpOneStep_mem_write_ptsTo_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)))) := by
  have huninit :
      (ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) : MtIProp) ⊢
        |==> ownMtFrag (atTid tid (fragPtsToUninit ea newBs.length)) := by
    rw [← hlen]
    exact ownMtFrag_bupd_of_world_bupd tid (fun _ => rfl) (ownFrag_fragPtsTo_uninit_of_full ea oldBs)
  have h1 :
      (iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) : MtIProp) ⊢
        |==> iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                   ownMtFrag (atTid tid (fragRegs rb)) ∗
                   ownMtFrag (atTid tid (fragPtsToUninit ea newBs.length))) := by
    refine (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl huninit).trans
      Iris.bupd_frame_left)).trans Iris.bupd_frame_left
  exact h1.trans ((Iris.BIUpdate.mono (wpOneStep_mem_write_uninit_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr)).trans
    bupd_wpOneStep)

/-- Memory store instruction step overwriting initialized writable bytes `fragPtsTo ea (.own 1) oldBs`
    in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_mem_write_ptsTo {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; try rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)))) :=
  (wpOneStep_mem_write_ptsTo_lc halign hdec hlen heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

private theorem wpOneStep_of_tpidr_not_discard {onExit : ProcessOutcome → Prop} {tid : Tid}
    {E : CoPset} {pc : BitVec 64} {P : MtIProp} {Post : Option (BitVec 64) → MtIProp}
    {dq : Iris.DFrac} {tp : BitVec 64}
    (hnot : ¬ TpidrDiscardOnly (fragTpidr dq tp).tpidr)
    (hP : P ⊢ ownMtFrag (atTid tid (fragTpidr dq tp))) :
    P ⊢ wpOneStep onExit tid E pc Post :=
  wpOneStep_of_state_false fun ms =>
    (Iris.BI.sep_mono .rfl hP).trans ((ownMtStateAuth_frag_tpidrDiscardOnly ms _).trans
      (Iris.BI.pure_mono fun h => hnot ((mtTpidrDiscardOnly_atTid_iff tid _).mp h)))

/-- `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_mrs_tpidr {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dq : Iris.DFrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragTpidr dq tp))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs (rb.writeReg64 rt tp))) ∗
              ownMtFrag (atTid tid (fragTpidr dq tp)))) := by
  cases dq with
  | own q =>
    exact wpOneStep_of_tpidr_not_discard (fun h => by cases h)
      (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)
  | ownDiscard q =>
    exact wpOneStep_of_tpidr_not_discard (fun h => by cases h)
      (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)
  | discard =>
    have hpre_eq :
        (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragTpidr .discard tp))) : MtIProp) =
          liftTidUPred tid (ownFrag (fragRegs rb • fragTpidr .discard tp)) := by
      rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
    have hpost_eq :
        (iprop(ownMtFrag (atTid tid (fragRegs (rb.writeReg64 rt tp))) ∗ ownMtFrag (atTid tid (fragTpidr .discard tp))) : MtIProp) =
          liftTidUPred tid (ownFrag (fragRegs (rb.writeReg64 rt tp) • fragTpidr .discard tp)) := by
      rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
    rw [hpre_eq, hpost_eq]
    refine (wpOneStep_of_world_step (onExit := onExit) (tid := tid) (E := E)
      (P := ownFrag (fragRegs rb • fragTpidr .discard tp))
      (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
        ownFrag (fragRegs (rb.writeReg64 rt tp) • fragTpidr .discard tp)))
      halign hdec ?_ ?_ (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
        (worldNoTpidrOwn_ownFrag (by rfl)))).trans wpOneStep_collapse_nextPc
    · intro ms ts _ hrun _
      exact Iris.BI.pure_intro
        ⟨by rw [isNonMtSpecialInst_eq, isExclStoreInstr_eq, isDitWriteInstr_eq, isExclLoadInstr_eq]
            exact Or.inl ⟨(by intro h; cases h), rfl, rfl, rfl⟩,
         step_pureMem_exists_of_running hrun⟩
    · intro s hrun hpc hfetch s' hmstep
      have hdrop :
          iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
                ownFrag (fragRegs rb • fragTpidr .discard tp)) ⊢
            iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr .discard tp)) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
      refine hdrop.trans ?_
      refine (assert_pure_l (stateInterp_ownFrag_pendingMovprfx s _)).trans (pure_sep_elim_l fun hmov => ?_)
      have hs'_eq : s' = execInstPure (.sysReg true 0x5e82#15 rt) s :=
        step_pureMem_non_svc_eq hfetch (by intro h; cases h) hmov hmstep
      subst hs'_eq
      refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
      have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
      have htp : s.tpidrEl0 = tp := by
        have hr2 : MachineRelProp s (fragTpidr .discard tp) := machineRelProp_mono hrel0 ⟨_, ORA.comm⟩
        have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
          Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr2.2.1.2)
        cases heq; rfl
      have heval_eq : execInstPure (.sysReg true 0x5e82#15 rt) s =
          (s.writeReg64 rt tp).advancePC := by
        rw [← htp]; rfl
      refine (stateInterp_ownFrag_bupd_update
        (s' := execInstPure (.sysReg true 0x5e82#15 rt) s)
        (b := fragRegs rb • fragTpidr .discard tp)
        (b' := fragRegs (rb.writeReg64 rt tp) • fragTpidr .discard tp) (fun bf hrel => by
          rw [← ORA.assoc] at hrel ⊢
          refine machineRelProp_update_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
            (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
          · rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; exact ⟨rfl, rfl⟩
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; rfl
          · rw [heval_eq]; cases rt <;> rfl
          · rw [heval_eq]; cases rt <;> rfl
          · rw [heval_eq]; cases rt <;> rfl)
        (fun h => execInstPure_userVaMapped _ h)
        (fun h => by rw [heval_eq]; cases rt <;> exact h)
        (fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hmov := fun h => by rw [heval_eq]; cases rt <;> exact h)
        (hhw := fun _ hr => hwMonRel_regs_update rfl rfl (by rw [heval_eq]; cases rt <;> rfl)
          (by rw [heval_eq]; cases rt <;> rfl) hr)).trans ?_
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = s.status := by
        rw [heval_eq]; cases rt <;> rfl
      have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
        rw [heval_eq]; cases rt <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc]
      exact pure_sep_intro_l ⟨hst'.trans hrun, hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- `MSR TPIDR_EL0, Xt` (`Instr.sysReg false 0x5e82#15 rt`) step in `wpOneStep` at arbitrary mask `E`.
    Vacuously sound in `.conc` mode because `MtMachineViewRel` enforces `MtTpidrDiscardOnly`
    (so exclusive `fragTpidr (.own 1) oldTp` is unsatisfiable against `ownMtStateAuth ms`). -/
theorem wpOneStep_msr_tpidr {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {oldTp : BitVec 64}
    (_halign : pc.toNat % 4 = 0)
    (_hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragTpidr (.own 1) oldTp))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb)) ∗
              ownMtFrag (atTid tid (fragTpidr (.own 1) (rb.readReg64 rt))))) :=
  wpOneStep_of_tpidr_not_discard (fun h => by cases h)
    (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)

/-- Lift any normal-returning `LinuxSyscallStep` for a non-MT-special syscall into `wpOneStep`
    at arbitrary mask `E`. -/
private theorem wpOneStep_of_nonSpecial_linuxSyscallStep
    {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hns : isMtSpecialSyscall nr = false)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q)
    (hnot_rtsig : nr ≠ SYS_RT_SIGACTION := by decide)
    (hQ_tp : WorldNoTpidrOwn Q := by
      first | infer_instance | exact worldNoTpidrOwn_ownFrag (by trivial))
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro _ _ h _ _ hc
      repeat (first | (rcases h with ⟨_, h⟩) | (rcases h with (h | h)))
      all_goals
        subst_vars
        try exact hc
        try simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, LinuxMemFrag.fragLazyFree, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageTok, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragBrk, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragSigActions, LinuxMemFrag.fragSigAltStack,
          LinuxMemFrag.fragSigMask, LinuxMemFrag.fragSigPending, LinuxMemFrag.fragFdOwn,
          LinuxMemFrag.fragFdCredit, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
          LinuxMemFrag.fragStderr, LinuxMemFrag.fragFsEntries, LinuxMemFrag.fragFsTree,
          LinuxMemFrag.fragChannelTrace, LinuxMemFrag.fragBrkUnmapped,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragStrictMode]) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb • ofLinux fPre))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗ liftTidUPred tid Q)) := by
  have hraw : RawStepAt4 svc0Word pc (ownFrag (fragRegs rb • ofLinux fPre)) Q :=
    rawStepAt4_of_linuxSyscallStep halign hnr hdisp hstep hpost hcodePost
  rw [← liftTidUPred_ownFrag tid (fragRegs rb • ofLinux fPre)]
  refine wpOneStep_of_rawStepAt4 hraw (fun inst' hdec' ms ts hts _ _ => ?_) hQ_tp
  rw [decode_svc0Word] at hdec'; cases hdec'
  have hdrop :
      Iris.BI.BIBase.Entails (PROP := MtIProp)
        iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
              liftTidUPred tid (ownFrag (fragRegs rb • ofLinux fPre)))
        iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb • ofLinux fPre))) := by
    rw [liftTidUPred_ownFrag]
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
  refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
  have hrel0 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb • ofLinux fPre) := by
    have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
    simpa [projectTid_atTid] using h1
  have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
    (exclOptRel_op_some_frame_none hrel0.1).2
  have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = nr := by
    rw [← hnr, ← hrb]; rfl
  rw [isNonMtSpecialInst_eq, isMtSpecialSvc_eq, hx8]
  have hbeq : (nr == SYS_RT_SIGACTION) = false := beq_false_of_ne hnot_rtsig
  exact Or.inr ⟨rfl, by rw [hns, hbeq]; rfl⟩

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`, in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_write_stdout_clamped {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
          ownMtFrag (atTid tid (fragStdout outBytes))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 n })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
              ownMtFrag (atTid tid (fragStdout (outBytes ++ bs.take n))))) := by
  intro n
  have hpre :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
             ownMtFrag (atTid tid (fragStdout outBytes))) : MtIProp) =
        ownMtFrag (atTid tid (fragRegs rb •
          ofLinux (LinuxMemFrag.fragPtsTo rb.x1 dq bs • LinuxMemFrag.fragStdout outBytes))) := by
    simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdout, atTid_op, ownMtFrag_op]
  have hpost :
      (iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 n })) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
             ownMtFrag (atTid tid (fragStdout (outBytes ++ bs.take n)))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n } •
          ofLinux (LinuxMemFrag.fragPtsTo rb.x1 dq bs •
            LinuxMemFrag.fragStdout (outBytes ++ bs.take n)))) := by
    simp only [liftTidUPred_ownFrag, ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdout,
      atTid_op, ownMtFrag_op]
  rw [hpre, hpost]
  exact wpOneStep_of_nonSpecial_linuxSyscallStep halign hnr (by rw [isMtSpecialSyscall_eq]; decide)
    (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_write_stdout_clamped hfd hlen hzero)
    (by rintro ret fPost ⟨rfl, rfl⟩; exact .rfl)

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`) in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_sys_write_stdout {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
          ownMtFrag (atTid tid (fragStdout outBytes))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := rb.x2 })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
              ownMtFrag (atTid tid (fragStdout (outBytes ++ bs))))) := by
  have hcl := wpOneStep_sys_write_stdout_clamped (onExit := onExit) (tid := tid) (E := E)
    (dq := dq) (outBytes := outBytes) halign hnr hfd hlen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`), clamped to `MAX_RW_COUNT`, in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_write_stderr_clamped {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 n })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
              ownMtFrag (atTid tid (fragStderr (errBytes ++ bs.take n))))) := by
  intro n
  have hpre :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
             ownMtFrag (atTid tid (fragStderr errBytes))) : MtIProp) =
        ownMtFrag (atTid tid (fragRegs rb •
          ofLinux (LinuxMemFrag.fragPtsTo rb.x1 dq bs • LinuxMemFrag.fragStderr errBytes))) := by
    simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStderr, atTid_op, ownMtFrag_op]
  have hpost :
      (iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 n })) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
             ownMtFrag (atTid tid (fragStderr (errBytes ++ bs.take n)))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n } •
          ofLinux (LinuxMemFrag.fragPtsTo rb.x1 dq bs •
            LinuxMemFrag.fragStderr (errBytes ++ bs.take n)))) := by
    simp only [liftTidUPred_ownFrag, ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStderr,
      atTid_op, ownMtFrag_op]
  rw [hpre, hpost]
  exact wpOneStep_of_nonSpecial_linuxSyscallStep halign hnr (by rw [isMtSpecialSyscall_eq]; decide)
    (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_write_stderr_clamped hfd hlen hzero)
    (by rintro ret fPost ⟨rfl, rfl⟩; exact .rfl)

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`) in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_sys_write_stderr {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
          ownMtFrag (atTid tid (fragStderr errBytes))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := rb.x2 })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 dq bs)) ∗
              ownMtFrag (atTid tid (fragStderr (errBytes ++ bs))))) := by
  have hcl := wpOneStep_sys_write_stderr_clamped (onExit := onExit) (tid := tid) (E := E)
    (dq := dq) (errBytes := errBytes) halign hnr hfd hlen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_read_stdin_clamped {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsToUninit rb.x1 rb.x2.toNat)) ∗
          ownMtFrag (atTid tid (fragStdin rem))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) chunk)) ∗
              ownMtFrag (atTid tid (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
                (rb.x2.toNat - chunk.length))) ∗
              ownMtFrag (atTid tid (fragStdin (rem.drop n))))) := by
  intro n chunk
  have hpre :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsToUninit rb.x1 rb.x2.toNat)) ∗
             ownMtFrag (atTid tid (fragStdin rem))) : MtIProp) =
        ownMtFrag (atTid tid (fragRegs rb •
          ofLinux (LinuxMemFrag.fragPtsToUninit rb.x1 rb.x2.toNat • LinuxMemFrag.fragStdin rem))) := by
    simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragStdin, atTid_op, ownMtFrag_op]
  have hpost :
      (iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) chunk)) ∗
             ownMtFrag (atTid tid (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
               (rb.x2.toNat - chunk.length))) ∗
             ownMtFrag (atTid tid (fragStdin (rem.drop n)))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          ofLinux (LinuxMemFrag.fragPtsTo rb.x1 (.own 1) chunk •
            (LinuxMemFrag.fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
              (rb.x2.toNat - chunk.length) •
             LinuxMemFrag.fragStdin (rem.drop n))))) := by
    simp only [liftTidUPred_ownFrag, ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit,
      ofLinux_fragStdin, atTid_op, ownMtFrag_op]
  rw [hpre, hpost]
  have hzero' : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := fun hz =>
    hzero (BitVec.eq_of_toNat_eq hz)
  exact wpOneStep_of_nonSpecial_linuxSyscallStep halign hnr (by rw [isMtSpecialSyscall_eq]; decide)
    syscall_standard_read_dispatch
    (linuxSyscallStep_execReadRel_of_execRead (fun m os hrel => by
      obtain ⟨pos, hfd0, _, _, _⟩ := linuxMemRel_stdin_full (linuxMemRel_mono_right hrel)
      obtain ⟨slot, ofd, hlook, _, _, hof⟩ := fs_lookupFdSlot_eq_ok_of_fds (rawFd := 0#32) (by rfl) hfd0
      unfold FsState.lookupFd
      simp only [arm64ArgsOfRegs, hfd, hlook, hof, stdioStdinFd]
      rfl)
      (linuxStep_read_stdin_clamped (bufLen := rb.x2.toNat) hfd rfl hzero'))
    (by
      rintro ret fPost ⟨rfl, rfl⟩
      rw [list_drop_take_length rem n]
      exact .rfl)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) in `wpOneStep` at arbitrary mask `E`. -/
theorem wpOneStep_sys_read_stdin {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsToUninit rb.x1 rb.x2.toNat)) ∗
          ownMtFrag (atTid tid (fragStdin rem))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) chunk)) ∗
              ownMtFrag (atTid tid (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
                (rb.x2.toNat - chunk.length))) ∗
              ownMtFrag (atTid tid (fragStdin (rem.drop rb.x2.toNat))))) := by
  intro chunk
  have hcl := wpOneStep_sys_read_stdin_clamped (onExit := onExit) (tid := tid) (E := E)
    (pc := pc) (rb := rb) (rem := rem) halign hnr hfd hzero
  dsimp only at hcl
  rwa [Nat.min_eq_left hmax] at hcl

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) over an initialized writable buffer in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_read_stdin_ptsTo {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) oldBs)) ∗
          ownMtFrag (atTid tid (fragStdin rem))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })) ∗
              ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) chunk)) ∗
              ownMtFrag (atTid tid (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
                (rb.x2.toNat - chunk.length))) ∗
              ownMtFrag (atTid tid (fragStdin (rem.drop rb.x2.toNat))))) := by
  intro chunk
  have huninit :
      (ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) oldBs)) : MtIProp) ⊢
        |==> ownMtFrag (atTid tid (fragPtsToUninit rb.x1 rb.x2.toNat)) := by
    rw [← hlen]
    exact ownMtFrag_bupd_of_world_bupd tid (fun _ => rfl) (ownFrag_fragPtsTo_uninit_of_full rb.x1 oldBs)
  have h1 :
      (iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
             ownMtFrag (atTid tid (fragRegs rb)) ∗
             ownMtFrag (atTid tid (fragPtsTo rb.x1 (.own 1) oldBs)) ∗
             ownMtFrag (atTid tid (fragStdin rem))) : MtIProp) ⊢
        |==> iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
                   ownMtFrag (atTid tid (fragRegs rb)) ∗
                   ownMtFrag (atTid tid (fragPtsToUninit rb.x1 rb.x2.toNat)) ∗
                   ownMtFrag (atTid tid (fragStdin rem))) := by
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono huninit .rfl).trans
      Iris.BIUpdate.frame_right))).trans ?_
    exact (Iris.BI.sep_mono .rfl Iris.bupd_frame_left).trans Iris.bupd_frame_left
  exact h1.trans ((Iris.BIUpdate.mono (wpOneStep_sys_read_stdin halign hnr hfd hmax hzero)).trans
    bupd_wpOneStep)

/-- `SYS_rt_sigprocmask` (`135`) with `set = 0` and `oldset = 0` (`sigsetsize = 8`) in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_rt_sigprocmask_null {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := 0#64 })))) := by
  have hpre :
      (ownMtFrag (atTid tid (fragRegs rb)) : MtIProp) =
        ownMtFrag (atTid tid (fragRegs rb • ofLinux ({} : LinuxMemFrag))) := by
    have h0 : ofLinux ({} : LinuxMemFrag) = ({} : MachineFrag) := rfl
    rw [h0]
    exact congrArg (fun f => ownMtFrag (atTid tid f)) (uora_unit_right_id (fragRegs rb)).symm
  have hpost :
      (ownMtFrag (atTid tid (fragRegs { rb with x0 := 0#64 })) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs { rb with x0 := 0#64 } • ofLinux ({} : LinuxMemFrag))) := by
    have h0 : ofLinux ({} : LinuxMemFrag) = ({} : MachineFrag) := rfl
    rw [h0, liftTidUPred_ownFrag]
    exact congrArg (fun f => ownMtFrag (atTid tid f)) (uora_unit_right_id (fragRegs { rb with x0 := 0#64 })).symm
  rw [hpre, hpost]
  exact wpOneStep_of_nonSpecial_linuxSyscallStep halign hnr (by rw [isMtSpecialSyscall_eq]; decide)
    (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_query hset hold hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩; exact .rfl)

/-- `SYS_ioctl` (`29`) on a `.localFile` descriptor with a terminal-only command in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_ioctl_file {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {fd : BitVec 64} {dq : Iris.DFrac} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_IOCTL)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true := by decide) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragFdOwn fd dq entry))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := -ENOTTY })) ∗
              ownMtFrag (atTid tid (fragFdOwn fd dq entry)))) := by
  have hpre :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragFdOwn fd dq entry))) : MtIProp) =
        ownMtFrag (atTid tid (fragRegs rb • ofLinux (LinuxMemFrag.fragFdOwn fd dq entry))) := by
    simp only [ofLinux_fragFdOwn, atTid_op, ownMtFrag_op]
  have hpost :
      (iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := -ENOTTY })) ∗
             ownMtFrag (atTid tid (fragFdOwn fd dq entry))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs { rb with x0 := -ENOTTY } •
          ofLinux (LinuxMemFrag.fragFdOwn fd dq entry))) := by
    simp only [liftTidUPred_ownFrag, ofLinux_fragFdOwn, atTid_op, ownMtFrag_op]
  rw [hpre, hpost]
  exact wpOneStep_of_nonSpecial_linuxSyscallStep halign hnr (by rw [isMtSpecialSyscall_eq]; decide)
    (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_file hnonneg hfd hkind hcmd)
    (by rintro ret fPost ⟨rfl, rfl⟩; exact .rfl)

/-- `SYS_close` (`57`) on a dynamic `.localFile` / `.localDir` descriptor in `wpOneStep`
    at arbitrary mask `E`. -/
theorem wpOneStep_sys_close {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : MachineRegs} {fd : BitVec 64} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOSE)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 svc0Word))) ∗
          ownMtFrag (atTid tid (fragRegs rb)) ∗
          ownMtFrag (atTid tid (fragFdOwn fd (.own 1) entry))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs { rb with x0 := 0#64 })) ∗
              ownMtFrag (atTid tid (fragFdCredit 1)))) := by
  have hpre :
      (iprop(ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag (atTid tid (fragFdOwn fd (.own 1) entry))) : MtIProp) =
        ownMtFrag (atTid tid (fragRegs rb • ofLinux (LinuxMemFrag.fragFdOwn fd (.own 1) entry))) := by
    simp only [ofLinux_fragFdOwn, atTid_op, ownMtFrag_op]
  have hpost :
      (iprop(ownMtFrag (atTid tid (fragRegs { rb with x0 := 0#64 })) ∗
             ownMtFrag (atTid tid (fragFdCredit 1))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegs { rb with x0 := 0#64 } •
          ofLinux (LinuxMemFrag.fragFdCredit 1))) := by
    simp only [liftTidUPred_ownFrag, ofLinux_fragFdCredit, atTid_op, ownMtFrag_op]
  rw [hpre, hpost]
  exact wpOneStep_of_nonSpecial_linuxSyscallStep halign hnr (by rw [isMtSpecialSyscall_eq]; decide)
    (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_close hnonneg hfd hrange hkind)
    (by rintro ret fPost ⟨rfl, rfl⟩; exact .rfl)

/-- Pure/branching register-only instruction step in `wpOneStep` over `fragRegsRaw rb` (leaving
    `concExclMonAtFrag` untouched so concurrent LL/SC reservations frame across pure instructions
    between `LDXR` and `STXR`), minting `£ 1`. -/
theorem wpOneStep_pure_instr_raw_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _; rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗ ownMtFrag (atTid tid (fragRegsRaw rb')))) := by
  rw [← liftTidUPred_ownFrag tid (fragRegsRaw rb), ← liftTidUPred_ownFrag tid (fragRegsRaw rb')]
  refine (wpOneStep_of_world_step_lc (onExit := onExit) (tid := tid) (E := E)
    (P := ownFrag (fragRegsRaw rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegsRaw rb')))
    halign hdec ?_ ?_ (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
      (worldNoTpidrOwn_ownFrag (by trivial)))).trans wpOneStep_collapse_nextPc_lc
  · intro ms ts hts hrun hpc
    have hdrop :
        iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              liftTidUPred tid (ownFrag (fragRegsRaw rb))) ⊢
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegsRaw rb))) := by
      rw [liftTidUPred_ownFrag]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
    have hrb_single : MachineRelProp (ms.toThreadSingle ts) (fragRegsRaw rb) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb := hrb_single.1
    have hev := heval { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩, exclFails := [true] } hrun hpc hrb
    have hnot_stxr : isExclStoreInstr inst = false :=
      not_isExclStoreInstr_of_exclFails_preserved
        (s := { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩ })
        hev.1 hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨h_not_svc, hnot_stxr, h_not_dit, hnot_ldxr⟩,
      step_pureMem_exists_of_running hrun⟩
  · intro s hrun hpc hfetch s' hmstep
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegsRaw rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegsRaw rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_pendingMovprfx s (fragRegsRaw rb))).trans (pure_sep_elim_l fun hmov => ?_)
    have hs'_eq : s' = execInstPure inst s := step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep hdet
    subst hs'_eq
    refine (assert_pure_l ((stateInterp_ownFrag_rel s (fragRegsRaw rb)).trans
      (Iris.BI.pure_mono fun hr => hr.1))).trans (pure_sep_elim_l fun hrb => ?_)
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl'⟩ := heval s hrun hpc hrb
    refine (stateInterp_ownFrag_bupd_update (fun bf hrel =>
      machineRelProp_update_regsRaw hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
        hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s)
        (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun _ ⟨haddr, hz, hc, hcpu⟩ =>
        ⟨by dsimp only [arm64LinuxCpuView]; rw [hexclMon s hrun hpc hrb]; exact haddr,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_zvaGranule inst s]; exact hz ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cacheLine inst s]; exact hc ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cpu inst s]; exact hcpu ag hag⟩)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    exact pure_sep_intro_l ⟨hst', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Pure/branching register-only instruction step in `wpOneStep` over `fragRegsRaw rb` (leaving
    `concExclMonAtFrag` untouched). -/
theorem wpOneStep_pure_instr_raw {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _; rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗ ownMtFrag (atTid tid (fragRegsRaw rb')))) :=
  (wpOneStep_pure_instr_raw_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr hexclMon).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Memory load instruction step in `wpOneStep` over `fragRegsRaw rb` and `fragPtsTo ea dq bs`
    (leaving `concExclMonAtFrag` untouched), minting `£ 1`. -/
theorem wpOneStep_mem_read_raw_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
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
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _; rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(Iris.LaterCredits.lc 1 ∗ ⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegsRaw rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs)))) := by
  have hpre_eq :
      (iprop(ownMtFrag (atTid tid (fragRegsRaw rb)) ∗ ownMtFrag (atTid tid (fragPtsTo ea dq bs))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegsRaw rb • fragPtsTo ea dq bs)) := by
    rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
  have hpost_eq :
      (iprop(ownMtFrag (atTid tid (fragRegsRaw rb')) ∗ ownMtFrag (atTid tid (fragPtsTo ea dq bs))) : MtIProp) =
        liftTidUPred tid (ownFrag (fragRegsRaw rb' • fragPtsTo ea dq bs)) := by
    rw [liftTidUPred_ownFrag, atTid_op, ownMtFrag_op]
  rw [hpre_eq, hpost_eq]
  refine (wpOneStep_of_world_step_lc (onExit := onExit) (tid := tid) (E := E)
    (P := ownFrag (fragRegsRaw rb • fragPtsTo ea dq bs))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegsRaw rb' • fragPtsTo ea dq bs)))
    halign hdec ?_ ?_ (fun _ => @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _)
      (worldNoTpidrOwn_ownFrag (by trivial)))).trans wpOneStep_collapse_nextPc_lc
  · intro ms ts hts hrun hpc
    have hdrop :
        Iris.BI.BIBase.Entails (PROP := MtIProp)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
                liftTidUPred tid (ownFrag (fragRegsRaw rb • fragPtsTo ea dq bs)))
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegsRaw rb • fragPtsTo ea dq bs))) := by
      rw [liftTidUPred_ownFrag]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine (hdrop.trans (ownMtStateAuth_frag_agree ms _)).trans (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ?_)
    have hrel0 : MachineRelProp (ms.toThreadSingle ts) (fragRegsRaw rb • fragPtsTo ea dq bs) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
      simpa [projectTid_atTid] using h1
    have hrb : MachineRegs.ofState (ms.toThreadSingle ts) = rb :=
      (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo ea dq bs • fragRegsRaw rb) := by
      rw [ORA.comm]; exact hrel0
    obtain ⟨_, hcr, hreadBytes, hread8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    have hev := heval { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩, exclFails := [true] }
      hrun hpc hrb hcr hreadBytes hread8
    have hnot_stxr : isExclStoreInstr inst = false :=
      not_isExclStoreInstr_of_exclFails_preserved
        (s := { ms.toThreadSingle ts with exclMon := some ⟨0#64, 0⟩ })
        hev.1 hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨by rw [isNonMtSpecialInst_eq]; exact Or.inl ⟨h_not_svc, hnot_stxr, h_not_dit, hnot_ldxr⟩,
      step_pureMem_exists_of_running hrun⟩
  · intro s hrun hpc hfetch s' hmstep
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
              ownFrag (fragRegsRaw rb • fragPtsTo ea dq bs)) ⊢
          iprop(StateInterp s ∗ ownFrag (fragRegsRaw rb • fragPtsTo ea dq bs)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_pendingMovprfx s _)).trans (pure_sep_elim_l fun hmov => ?_)
    have hs'_eq : s' = execInstPure inst s := step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep hdet
    subst hs'_eq
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegsRaw rb) := by
      rw [ORA.comm]; exact hrel0
    obtain ⟨_, hcr, hreadBytes, hread8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl'⟩ := heval s hrun hpc hrb hcr hreadBytes hread8
    refine (stateInterp_ownFrag_bupd_update
      (b := fragRegsRaw rb • fragPtsTo ea dq bs)
      (b' := fragRegsRaw rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regsRaw hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s)
          (congrArg AsmCore.LinuxOsState.isStackByte (execInstPure_os_eq inst s)))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq (s := s) inst h_not_msr_fpcr).trans h)
      (hmov := fun h => execInstPure_pendingMovprfx_none inst h hnm)
      (hhw := fun _ ⟨haddr, hz, hc, hcpu⟩ =>
        ⟨by dsimp only [arm64LinuxCpuView]; rw [hexclMon s hrun hpc hrb hcr]; exact haddr,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_zvaGranule inst s]; exact hz ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cacheLine inst s]; exact hc ag hag,
         by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cpu inst s]; exact hcpu ag hag⟩)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    exact pure_sep_intro_l ⟨hst', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Memory load instruction step in `wpOneStep` over `fragRegsRaw rb` and `fragPtsTo ea dq bs`
    (leaving `concExclMonAtFrag` untouched). -/
theorem wpOneStep_mem_read_raw {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true → s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_dit : isDitWriteInstr inst = false := by rw [MtIris.isDitWriteInstr_eq]; rfl)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl)
    (hnot_ldxr : isExclLoadInstr inst = false := by rw [MtIris.isExclLoadInstr_eq]; rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _; rfl) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (atTid tid (fragPtsTo ea dq bs))) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some nextPc⌝ ∗
              ownMtFrag (atTid tid (fragRegsRaw rb')) ∗
              ownMtFrag (atTid tid (fragPtsTo ea dq bs)))) :=
  (wpOneStep_mem_read_raw_lc halign hdec heval h_not_svc h_not_dit h_not_msr_fpcr hdet hnm hnot_ldxr hexclMon).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-- Concurrent `CLREX` (`Instr.barrier crm 2#3`) step clearing a concurrent exact-or-cleared
    exclusive-monitor reservation `concExclMonAtFrag tid ea sz` back to wildcard `fragRegs rb`. -/
theorem wpOneStep_clrex_concExclMonAt {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {sz : Nat} {word : BitVec 32} {crm : BitVec 4} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (concExclMonAtFrag tid ea sz)) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
              ownMtFrag (atTid tid (fragRegs rb)))) := by
  have hpull :
      (iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
             ownMtFrag (concExclMonAtFrag tid ea sz)) : MtIProp) ⊢
        iprop(ownMtFrag (concExclMonAtFrag tid ea sz) ∗
              (ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               ownMtFrag (atTid tid (fragRegsRaw rb)))) :=
    Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_comm.mp
  refine hpull.trans ((Iris.BI.sep_mono .rfl (Iris.BI.wand_intro ?_)).trans
    wpOneStep_forget_concExclMonAt)
  have hpack :
      (iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              ownMtFrag (atTid tid (fragRegsRaw rb))) ∗
             ownMtFrag (atTid tid (fragExclMon none))) : MtIProp) ⊢
        iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              ownMtFrag (atTid tid (fragRegs rb))) := by
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    rw [← ownMtFrag_op, ← atTid_op, ← fragRegs_eq_raw_op_exclMon]
  exact hpack.trans (wpOneStep_pure_instr halign hdec
    (fun s hrun hpc hrb => ⟨hrun, by simp [execInstPure, CpuState.advancePC, CpuState.clearExclMon, hpc],
      hrb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (h_not_dit := by rw [isDitWriteInstr_eq])
    (hnot_ldxr := by rw [isExclLoadInstr_eq]))

/-- Concurrent `STXR*`/`STLXR*` step on uninitialized writable memory `fragPtsToUninit ea sz.bytes`
    with concurrent exact-or-cleared exclusive-monitor reservation `concExclMonAtFrag tid ea sz.bytes`
    and step-indexed failure fuel `laterFalse k` (`▷^k ⌜False⌝`), matching
    `wpOneStep_stxr_ptsTo_laterFalse`. -/
theorem wpOneStep_stxr_uninit_laterFalse {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
          ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
          ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
          ownMtFrag (atTid tid (fragPtsToUninit ea sz.bytes)) ∗
          laterFalse k) ⊢
      wpOneStep onExit tid E pc (fun opc =>
        iprop(⌜opc = some (pc + 4#64)⌝ ∗
          ((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
            ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗
            laterFalse k) ∨
           (⌜0 < k⌝ ∗
            ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
            ownMtFrag (atTid tid (fragPtsToUninit ea sz.bytes)) ∗
            laterFalse (k - 1))))) := by
  have hpull :
      iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
            ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
            ownMtFrag (atTid tid (fragPtsToUninit ea sz.bytes)) ∗
            laterFalse k) ⊢
        iprop(ownMtFrag (atTid tid (fragPtsToUninit ea sz.bytes)) ∗
              (ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
               ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
               laterFalse k)) := by
    have hperm : ∀ A B C D F : MtIProp, iprop(A ∗ B ∗ C ∗ D ∗ F) ⊢ iprop(D ∗ (A ∗ B ∗ C ∗ F)) :=
      fun A B C D F => by
        calc iprop(A ∗ B ∗ C ∗ D ∗ F)
            ⊢ iprop(A ∗ B ∗ (D ∗ (C ∗ F))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))
          _ ⊢ iprop(A ∗ (D ∗ (B ∗ (C ∗ F)))) :=
              Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
          _ ⊢ iprop(D ∗ (A ∗ B ∗ C ∗ F)) :=
              Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
    exact hperm _ _ _ _ _
  refine hpull.trans (wpOneStep_materialize_uninit ea sz.bytes fun oldBs hlen_old => ?_)
  have hpush :
      iprop(ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
            (ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
             ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
             ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
             laterFalse k)) ⊢
        iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              ownMtFrag (atTid tid (fragRegsRaw rb)) ∗
              ownMtFrag (concExclMonAtFrag tid ea sz.bytes) ∗
              ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) ∗
              laterFalse k) := by
    have hperm : ∀ A B C D F : MtIProp, iprop(D ∗ (A ∗ B ∗ C ∗ F)) ⊢ iprop(A ∗ B ∗ C ∗ D ∗ F) :=
      fun A B C D F => by
        calc iprop(D ∗ (A ∗ B ∗ C ∗ F))
            ⊢ iprop(A ∗ (D ∗ (B ∗ (C ∗ F)))) :=
              Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
          _ ⊢ iprop(A ∗ B ∗ (D ∗ (C ∗ F))) :=
              Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
          _ ⊢ iprop(A ∗ B ∗ C ∗ D ∗ F) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))
    exact hperm _ _ _ _ _
  refine hpush.trans ((wpOneStep_stxr_ptsTo_laterFalse (onExit := onExit) (E := E)
    halign hdec hea hsp hal hlen_old hlen_new hwrite).trans ?_)
  refine (wpOneStep_mono (Post2 := fun opc =>
    iprop(|==> (⌜opc = some (pc + 4#64)⌝ ∗
      ((ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 0#64))) ∗
        ownMtFrag (atTid tid (fragPtsTo ea (.own 1) newBs)) ∗
        laterFalse k) ∨
       (⌜0 < k⌝ ∗
        ownMtFrag (atTid tid (fragRegs (rb.writeReg .W32 rs 1#64))) ∗
        ownMtFrag (atTid tid (fragPtsToUninit ea sz.bytes)) ∗
        laterFalse (k - 1)))))) fun opc => ?_).trans wpOneStep_bupd_post
  have huninit :
      (ownMtFrag (atTid tid (fragPtsTo ea (.own 1) oldBs)) : MtIProp) ⊢
        |==> ownMtFrag (atTid tid (fragPtsToUninit ea sz.bytes)) := by
    rw [← hlen_old]
    exact ownMtFrag_bupd_of_world_bupd tid (fun _ => rfl) (ownFrag_fragPtsTo_uninit_of_full ea oldBs)
  refine (Iris.BI.sep_mono .rfl (Iris.BI.or_elim ?_ ?_)).trans Iris.bupd_frame_left
  · exact Iris.BI.or_intro_l.trans Iris.BIUpdate.intro
  · refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono huninit .rfl).trans
      Iris.BIUpdate.frame_right))).trans ?_
    refine ((Iris.BI.sep_mono .rfl Iris.bupd_frame_left).trans Iris.bupd_frame_left).trans ?_
    exact Iris.BIUpdate.mono Iris.BI.or_intro_r

/-! ## Process-Wide Mapped-Page Unmap Authority (`mtMappedPageTok`, `mtMappedPageRange`) -/

/-- Exclusive VMA-unmap authority for 4 KiB virtual page `p` (`[p * 4096, p * 4096 + 4096)`),
    backed by `LinuxUR.mappedPages` inside Slot 2 (`MtMachineUR`). -/
@[expose] def mtMappedPageTok {Extra : Nat → Iris.GFunctor} (p : Nat) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux (LinuxMemFrag.fragMappedPageTok p)))

/-- Exclusive VMA-unmap authority for contiguous 4 KiB virtual pages `[basePage, basePage + count)`,
    backed by `LinuxUR.mappedPages` inside Slot 2 (`MtMachineUR`). -/
@[expose] def mtMappedPageRange {Extra : Nat → Iris.GFunctor} (basePage count : Nat) :
    MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux (LinuxMemFrag.fragMappedPageRange basePage count)))

instance instTimelessMtMappedPageTok {Extra : Nat → Iris.GFunctor} (p : Nat) :
    Iris.BI.Timeless (mtMappedPageTok (Extra := Extra) p) :=
  instTimelessOwnMtFrag _

instance instTimelessMtMappedPageRange {Extra : Nat → Iris.GFunctor} (basePage count : Nat) :
    Iris.BI.Timeless (mtMappedPageRange (Extra := Extra) basePage count) :=
  instTimelessOwnMtFrag _

theorem mtMappedPageTok_excl {Extra : Nat → Iris.GFunctor} (p : Nat) :
    iprop(mtMappedPageTok (Extra := Extra) p ∗ mtMappedPageTok p) ⊢
      (iprop(⌜False⌝) : MtIPropFor Extra) := by
  unfold mtMappedPageTok ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have ⟨_, hvr⟩ := (Iris.View.frag_validN_iff (R := MtMachineViewRel) (n := 0)).mp (hv.validN (n := 0))
  have hvfrag : ✓ (atTid mainTid (ofLinux (LinuxMemFrag.fragMappedPageTok p)) •
      atTid mainTid (ofLinux (LinuxMemFrag.fragMappedPageTok p))) :=
    mtMachineRelPropOom_valid hvr.2.2.1
  exact LinuxMemFrag.fragMappedPageTok_op_self_not_valid p hvfrag.2.1

@[simp] theorem mtMappedPageRange_zero {Extra : Nat → Iris.GFunctor} (basePage : Nat) :
    mtMappedPageRange (Extra := Extra) basePage 0 = (iprop(emp) : MtIPropFor Extra) := by
  unfold mtMappedPageRange
  rw [LinuxMemFrag.fragMappedPageRange_zero]
  change ownMtFrag (Extra := Extra) (atTid mainTid ({} : MachineFrag)) = _
  rw [atTid_unit, ownMtFrag_unit]

theorem mtMappedPageRange_one {Extra : Nat → Iris.GFunctor} (basePage : Nat) :
    mtMappedPageRange (Extra := Extra) basePage 1 = mtMappedPageTok (Extra := Extra) basePage := by
  unfold mtMappedPageRange mtMappedPageTok
  rw [LinuxMemFrag.fragMappedPageRange_one]

theorem mtMappedPageRange_add {Extra : Nat → Iris.GFunctor} (basePage a b : Nat) :
    mtMappedPageRange (Extra := Extra) basePage (a + b) =
      iprop(mtMappedPageRange (Extra := Extra) basePage a ∗
            mtMappedPageRange (basePage + a) b) := by
  unfold mtMappedPageRange
  rw [LinuxMemFrag.fragMappedPageRange_add, ofLinux_op, atTid_op, ownMtFrag_op]

theorem mtMappedPageRange_succ {Extra : Nat → Iris.GFunctor} (basePage count : Nat) :
    mtMappedPageRange (Extra := Extra) basePage (count + 1) =
      iprop(mtMappedPageTok (Extra := Extra) basePage ∗
            mtMappedPageRange (basePage + 1) count) := by
  unfold mtMappedPageRange mtMappedPageTok
  rw [LinuxMemFrag.fragMappedPageRange_succ, ofLinux_op, atTid_op, ownMtFrag_op]

theorem mtMappedPageRange_split_bytes {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {n1 n2 : Nat}
    (halign : addr.toNat % Arm64.PAGE_SIZE = 0)
    (hn1 : n1 % Arm64.PAGE_SIZE = 0)
    (hn2 : n2 % Arm64.PAGE_SIZE = 0)
    (hbound : addr.toNat + n1 + n2 ≤ 2 ^ 64) :
    mtMappedPageRange (Extra := Extra) (addr.toNat / Arm64.PAGE_SIZE)
        ((n1 + n2) / Arm64.PAGE_SIZE) =
      iprop(mtMappedPageRange (Extra := Extra) (addr.toNat / Arm64.PAGE_SIZE)
              (n1 / Arm64.PAGE_SIZE) ∗
            mtMappedPageRange ((addr + BitVec.ofNat 64 n1).toNat / Arm64.PAGE_SIZE)
              (n2 / Arm64.PAGE_SIZE)) := by
  have hdiv : (n1 + n2) / Arm64.PAGE_SIZE = n1 / Arm64.PAGE_SIZE + n2 / Arm64.PAGE_SIZE := by
    have hp : Arm64.PAGE_SIZE = 4096 := rfl
    rw [hp] at hn1 hn2 ⊢
    omega
  rw [hdiv, mtMappedPageRange_add]
  by_cases hn2z : n2 = 0
  · subst hn2z
    simp [mtMappedPageRange_zero]
  · have hlt : addr.toNat + n1 < 2 ^ 64 := by omega
    have hadd : (addr + BitVec.ofNat 64 n1).toNat = addr.toNat + n1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hn1_lt : n1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hn1_lt, Nat.mod_eq_of_lt hlt]
    have hpg_add : (addr.toNat + n1) / Arm64.PAGE_SIZE =
        addr.toNat / Arm64.PAGE_SIZE + n1 / Arm64.PAGE_SIZE := by
      have hp : Arm64.PAGE_SIZE = 4096 := rfl
      rw [hp] at halign hn1 ⊢
      omega
    rw [hadd, hpg_add]

end AtomSep.MtIris
