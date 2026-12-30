/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.IPM.Arm64
meta import ProofLib.Arm64.IPM.Arm64

/-!
# Higher-Order Iris Concurrency Integration for `ProofLib.IPM` (`ProofLib.IPM.Concurrent`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Integrates the sealed `AtomSep.SepProp` concurrency primitives (`later` `▷`,
  `fupd` `|={E1,E2}=>`, `inv`, `loeb`, `MtWp`, `WpOneStep`, `SepTimeless`, `Objective`) into
  `ProofLib.IPM` (`ipm` tactic DSL and `EnvsEntails`).
- **Contents**:
  1. Core fancy-update, mask-monotonicity, and `WpOneStep` / `later` lemmas built strictly on
     `ProofLib.Logic.Core` exports.
  2. Open modality typeclass instances (`ElimBupd`, `ElimFupd`, `ElimModal`, `StripLater`,
     `EnvStripLater`, `SepPersistent` for `▷`).
  3. High-level `Entails` and `EnvsEntails` combinators for Löb induction (`ipm_loeb`,
     `mtWp_loeb_entails`), invariant allocation (`ipm_inv_alloc`, `ipm_inv_alloc_now`),
     atomic invariant opening (`ipm_inv_open`, `ipm_inv_open_timeless`), atomic stepping
     (`ipm_mtWp_step`, `ipm_mtWp_step_later`), and sequential-to-concurrent lifting
     (`ipm_reaches_to_mtWp`, `ipm_wpAt_to_mtWp`).
-/

public section

set_option autoImplicit false

namespace AtomSep.IPM

open Arm64 Arm64.Process AtomSep

private theorem sepConj_interleave (A B C D : SepProp) :
    ((A ∗ B) ∗ (C ∗ D)) = ((A ∗ C) ∗ (B ∗ D)) := by
  rw [sepConj_assoc A B (C ∗ D), ← sepConj_assoc B C D, sepConj_comm B C,
      sepConj_assoc C B D, ← sepConj_assoc A C (B ∗ D)]

private theorem sepConj_left_comm (A B C : SepProp) :
    (A ∗ (B ∗ C)) = (B ∗ (A ∗ C)) := by
  rw [← sepConj_assoc A B C, sepConj_comm A B, sepConj_assoc B A C]

/-! ## 1. Core Fancy-Update, Later, & `WpOneStep` Lemmas -/

/-- Chaining fancy updates: `P ⊢ |={E2,E3}=> Q` lifts to `(|={E1,E2}=> P) ⊢ |={E1,E3}=> Q`. -/
theorem fupd_elim {E1 E2 E3 : Mask} {P Q : SepProp} (h : P ⊢ |={E2,E3}=> Q) :
    (|={E1,E2}=> P) ⊢ |={E1,E3}=> Q :=
  (fupd_mono h).trans (fupd_trans Q)

/-- Combining two mask-preserving fancy updates across separating conjunction. -/
theorem fupd_sepConj (E : Mask) (P Q : SepProp) :
    ((|={E,E}=> P) ∗ (|={E,E}=> Q)) ⊢ |={E,E}=> (P ∗ Q) :=
  (fupd_frame_r E E P (|={E,E}=> Q)).trans
    ((fupd_mono (fupd_frame_l E E P Q)).trans (fupd_trans (P ∗ Q)))

/-- Mask monotonicity for mask-preserving fancy updates: `E2 ⊆ E1` lifts `|={E2,E2}=> P` to
    `|={E1,E1}=> P`. -/
theorem fupd_mask_mono {E1 E2 : Mask} (hsub : Mask.sub E2 E1) (P : SepProp) :
    (|={E2,E2}=> P) ⊢ |={E1,E1}=> P := by
  refine (Entails.of_eq (emp_sepConj _).symm).trans ?_
  refine (sepConj_mono_left _ (fupd_mask_subseteq hsub)).trans ?_
  refine (fupd_frame_r E1 E2 _ _).trans ?_
  refine fupd_elim ?_
  refine (fupd_frame_l E2 E2 (|={E2,E1}=> emp) P).trans ?_
  refine fupd_elim ?_
  refine (fupd_frame_r E2 E1 emp P).trans ?_
  exact fupd_mono (Entails.of_eq (emp_sepConj P))

/-- `▷ P` is persistent whenever `P` is persistent. -/
instance sepPersistent_later (P : SepProp) [hp : SepPersistent P] : SepPersistent (▷ P) :=
  instIpmLogicAtomSep.persistent_of_pers_eq (▷ P) (by
    change □ (▷ P) = ▷ P
    rw [← later_pers, pers_eq_self P])

/-- Eliminating a wand under `▷`: `(▷ (P -∗ Q)) ∗ ▷ P ⊢ ▷ Q`. -/
theorem later_wand_elim (P Q : SepProp) : ((▷ (P -∗ Q)) ∗ (▷ P)) ⊢ ▷ Q :=
  (Entails.of_eq (later_sep (P -∗ Q) P).symm).trans (later_mono (sepImp_mp P Q))

/-- Mask-preserving fancy updates eliminate into `WpOneStep` at the same mask. -/
theorem wpOneStep_fupd_left {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {Post : Option (BitVec 64) → SepProp} :
    (|={E,E}=> WpOneStep onExit E pc Post) ⊢ WpOneStep onExit E pc Post :=
  (fupd_mono (WpOneStep.mono fun opc => fupd_intro E (Post opc))).trans WpOneStep.fupd_open

/-- Mask-preserving fancy updates in the postcondition of `WpOneStep` eliminate automatically. -/
theorem wpOneStep_fupd_post {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {Post : Option (BitVec 64) → SepProp} :
    WpOneStep onExit E pc (fun opc => |={E,E}=> Post opc) ⊢ WpOneStep onExit E pc Post :=
  (fupd_intro E _).trans WpOneStep.fupd_open

/-- Mask weakening for `WpOneStep`: `E2 ⊆ E1` lifts `WpOneStep onExit E2 pc Post` to mask `E1`. -/
theorem wpOneStep_fupd_mask {onExit : ProcessOutcome → Prop} {E1 E2 : Mask} {pc : BitVec 64}
    {Post : Option (BitVec 64) → SepProp} (hsub : Mask.sub E2 E1) :
    WpOneStep onExit E2 pc Post ⊢ WpOneStep onExit E1 pc Post := by
  refine (Entails.of_eq (emp_sepConj _).symm).trans ?_
  refine (sepConj_mono_left _ (fupd_mask_subseteq hsub)).trans ?_
  refine (fupd_frame_r E1 E2 _ _).trans ?_
  refine (fupd_mono ?_).trans WpOneStep.fupd_open
  refine (Entails.of_eq (sepConj_comm _ _)).trans ?_
  refine (WpOneStep.frame_r (|={E2,E1}=> emp)).trans ?_
  refine WpOneStep.mono fun opc => ?_
  exact (fupd_frame_l E2 E1 (Post opc) emp).trans (fupd_mono (Entails.of_eq (sepConj_emp (Post opc))))

/-- Mask-weakening fancy-update elimination into `MtWp`: if `E2 ⊆ E1`, then
    `(|={E2,E2}=> MtWp onExit E1 pc) ⊢ MtWp onExit E1 pc`. -/
theorem mtWp_fupd_mask {onExit : ProcessOutcome → Prop} {E1 E2 : Mask} {pc : BitVec 64}
    (hsub : Mask.sub E2 E1) :
    (|={E2,E2}=> MtWp onExit E1 pc) ⊢ MtWp onExit E1 pc :=
  (fupd_mask_mono hsub _).trans MtWp.fupd_left

/-- Combine `WpOneStep` with a `▷`-guarded continuation into `MtWp`, stripping one `▷` across the
    atomic step via `WpOneStep.later_frame`. -/
theorem wpOneStep_bind_mtWp_later {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {Post : Option (BitVec 64) → SepProp} :
    (WpOneStep onExit E pc Post ∗
      (▷ (∀ₛ opc, Post opc -∗ match opc with | some pc' => MtWp onExit E pc' | none => emp))) ⊢
      MtWp onExit E pc := by
  refine (WpOneStep.later_frame _).trans ?_
  refine (WpOneStep.mono fun opc => ?_).trans WpOneStep.to_mtWp
  refine (Entails.of_eq (sepConj_comm _ _)).trans ?_
  refine (sepConj_mono_left _ (sepForall_elim _ opc)).trans ?_
  exact sepImp_mp _ _

/-- Derive timeless `▷`-elimination `(▷ P) ⊢ |={E,E}=> P` for any `Objective` and `SepTimeless`
    assertion whenever `E` contains an infinite namespace `N.mask ⊆ E`, via a one-shot invariant. -/
theorem later_fupd_of_sub_namespace (N : Namespace) {E : Mask} (hsub : Mask.sub N.mask E)
    (P : SepProp) [Objective P] [SepTimeless P] :
    (▷ P) ⊢ |={E,E}=> P := by
  refine (Entails.of_eq (emp_sepConj _).symm).trans ?_
  refine (sepConj_mono_left _ ((ghostExclNat_alloc 0).trans (bupd_fupd E _))).trans ?_
  refine (fupd_frame_r E E _ _).trans (fupd_elim ?_)
  refine (Entails.of_eq (sepExists_sepConj_left _ _)).trans (sepExists_elim fun γ => ?_)
  have hdisj : (▷ P) ⊢ ▷ (P ∨ₛ ghostExclNat γ 0) := later_mono (sepOr_intro_left P _)
  refine (sepConj_mono_right _ (hdisj.trans (inv_alloc N E (P ∨ₛ ghostExclNat γ 0)))).trans ?_
  refine (fupd_frame_l E E _ _).trans (fupd_elim ?_)
  refine (sepConj_mono_right _ (inv_acc_timeless N.mask E hsub (P ∨ₛ ghostExclNat γ 0))).trans ?_
  refine (fupd_frame_l E (Mask.diff E N.mask) _ _).trans (fupd_elim ?_)
  refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
  refine (sepConj_mono_left _ (Entails.of_eq (sepConj_comm _ _))).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (Entails.of_eq (sepOr_sepConj_left _ _ _)).trans (sepOr_elim ?_ ?_)
  · have hclose : (ghostExclNat γ 0 ∗ ((P ∨ₛ ghostExclNat γ 0) -∗ |={Mask.diff E N.mask,E}=> emp)) ⊢
        |={Mask.diff E N.mask,E}=> emp :=
      (Entails.of_eq (sepConj_comm _ _)).trans
        ((sepConj_mono_right _ (sepOr_intro_right P (ghostExclNat γ 0))).trans (sepImp_mp _ _))
    exact (sepConj_mono_right P hclose).trans
      ((fupd_frame_l (Mask.diff E N.mask) E P emp).trans (fupd_mono (Entails.of_eq (sepConj_emp P))))
  · refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
    refine (sepConj_mono_left _ (ghostExclNat_disjoint γ 0 0)).trans ?_
    exact pure_sepConj_elim_left False.elim

/-- Timeless `▷`-elimination at `Mask.top` for any `Objective` and `SepTimeless` assertion. -/
theorem later_fupd_top (P : SepProp) [Objective P] [SepTimeless P] :
    (▷ P) ⊢ |={Mask.top,Mask.top}=> P :=
  later_fupd_of_sub_namespace Namespace.root (Namespace.sub_top Namespace.root) P

/-! ## 2. Open Modality Typeclasses (`ElimBupd`, `ElimFupd`, `ElimModal`, `StripLater`) -/

/-- Fancy updates absorb basic updates `|==>`. -/
instance instElimBupdFupd (E1 E2 : Mask) (Q : SepProp) : ElimBupd (|={E1,E2}=> Q) where
  elim_bupd := (bupd_fupd E1 _).trans (fupd_trans Q)

/-- Concurrent `MtWp` absorbs basic updates `|==>`. -/
instance instElimBupdMtWp (onExit : ProcessOutcome → Prop) (E : Mask) (pc : BitVec 64) :
    ElimBupd (MtWp onExit E pc) where
  elim_bupd := MtWp.bupd_left

/-- Single-step concurrent `WpOneStep` absorbs basic updates `|==>`. -/
instance instElimBupdWpOneStep (onExit : ProcessOutcome → Prop) (E : Mask) (pc : BitVec 64)
    (Post : Option (BitVec 64) → SepProp) :
    ElimBupd (WpOneStep onExit E pc Post) where
  elim_bupd := WpOneStep.bupd_left

/-- Open typeclass witnessing that goal `Q` absorbs a mask-preserving fancy update at mask `E`
    (`(|={E,E}=> Q) ⊢ Q`), with `E` synthesized as an `outParam` from `Q`. -/
class ElimFupd (Q : SepProp) (E : outParam Mask) : Prop where
  elim_fupd : (|={E,E}=> Q) ⊢ Q

instance instElimFupdFupd (E1 E2 : Mask) (Q : SepProp) : ElimFupd (|={E1,E2}=> Q) E1 where
  elim_fupd := fupd_trans Q

instance instElimFupdMtWp (onExit : ProcessOutcome → Prop) (E : Mask) (pc : BitVec 64) :
    ElimFupd (MtWp onExit E pc) E where
  elim_fupd := MtWp.fupd_left

instance instElimFupdWpOneStep (onExit : ProcessOutcome → Prop) (E : Mask) (pc : BitVec 64)
    (Post : Option (BitVec 64) → SepProp) :
    ElimFupd (WpOneStep onExit E pc Post) E where
  elim_fupd := wpOneStep_fupd_left

instance instElimFupdSepImp (E : Mask) (P Q : SepProp) [ElimFupd Q E] :
    ElimFupd (P -∗ Q) E where
  elim_fupd :=
    sepImp_intro ((fupd_frame_r E E (P -∗ Q) P).trans
      ((fupd_mono (sepImp_mp P Q)).trans ElimFupd.elim_fupd))

instance instElimFupdSepForall {α : Sort _} (E : Mask) (Φ : α → SepProp)
    [∀ x, ElimFupd (Φ x) E] :
    ElimFupd (∀ₛ x, Φ x) E where
  elim_fupd :=
    sepForall_intro fun x =>
      (fupd_mono (sepForall_elim Φ x)).trans (ElimFupd.elim_fupd (Q := Φ x) (E := E))

/-- Open `ElimModal` instance eliminating a mask-preserving fancy update `|={E,E}=> P` into any
    goal satisfying `ElimFupd Q E` (`|={E,E3}=> _`, `MtWp onExit E pc`, `WpOneStep onExit E pc _`,
    and wands/foralls over them). -/
instance instElimModalFupd (E : Mask) (P Q : SepProp) [ElimFupd Q E] :
    ElimModal (|={E,E}=> P) P Q where
  elim_modal {R} h :=
    (fupd_frame_r E E P R).trans ((fupd_mono h).trans ElimFupd.elim_fupd)

/-- Open `ElimModal` instance stripping `▷` from any `Objective` + `SepTimeless` hypothesis into
    any `Mask.top` fancy-update-absorbing goal (`|={Mask.top,E2}=> _`, `MtWp onExit Mask.top pc`,
    `WpOneStep onExit Mask.top pc _`, and wands/foralls over them). -/
instance instElimModalLaterTimelessTop (P Q : SepProp)
    [Objective P] [SepTimeless P] [ElimFupd Q Mask.top] :
    ElimModal (▷ P) P Q where
  elim_modal {R} h :=
    (sepConj_mono_left R (later_fupd_top P)).trans
      ((fupd_frame_r Mask.top Mask.top P R).trans ((fupd_mono h).trans ElimFupd.elim_fupd))

/-- Typeclass `StripLater P P'` witnessing `P ⊢ ▷ P'`, used to strip one outer `▷` from
    `▷`-guarded hypotheses while lifting unguarded hypotheses via `later_intro`. -/
class StripLater (P : SepProp) (P' : outParam SepProp) : Prop where
  strip_later : P ⊢ ▷ P'

instance (priority := high) instStripLaterLater (P : SepProp) : StripLater (▷ P) P where
  strip_later := Entails.refl (▷ P)

instance (priority := high) instStripLaterSepConj (P1 P2 P1' P2' : SepProp)
    [h1 : StripLater P1 P1'] [h2 : StripLater P2 P2'] :
    StripLater (P1 ∗ P2) (P1' ∗ P2') where
  strip_later := (sepConj_mono h1.strip_later h2.strip_later).trans
    (Entails.of_eq (later_sep P1' P2').symm)

instance (priority := high) instStripLaterPers (P P' : SepProp) [h : StripLater P P'] :
    StripLater (□ P) (□ P') where
  strip_later := (pers_mono h.strip_later).trans (Entails.of_eq (later_pers P').symm)

instance (priority := low) instStripLaterDefault (P : SepProp) : StripLater P P where
  strip_later := later_intro P

/-- Environment-level `StripLater`: maps `Δ` to `Δ'` by stripping one outer `▷` from every
    `▷`-guarded leaf while leaving unguarded leaves intact. -/
class EnvStripLater (Δ : Env SepProp) (Δ' : outParam (Env SepProp)) : Prop where
  env_strip_later : Δ.interp ⊢ ▷ Δ'.interp

instance instEnvStripLaterEmpty : EnvStripLater .empty .empty where
  env_strip_later := later_intro emp

instance instEnvStripLaterLeaf (name : String) (P P' : SepProp) [h : StripLater P P'] :
    EnvStripLater (.leaf name P) (.leaf name P') where
  env_strip_later := h.strip_later

instance instEnvStripLaterNode (l r l' r' : Env SepProp)
    [hl : EnvStripLater l l'] [hr : EnvStripLater r r'] :
    EnvStripLater (.node l r) (.node l' r') where
  env_strip_later := (sepConj_mono hl.env_strip_later hr.env_strip_later).trans
    (Entails.of_eq (later_sep l'.interp r'.interp).symm)

/-! ## 3. High-Level Concurrent Combinators (`Entails` & `EnvsEntails`) -/

/-! ### 3a. Löb Induction (`mtWp_loeb_*`, `ipm_loeb`, `ipm_loeb_empty`) -/

/-- Parameterized Löb induction for `MtWp` over arbitrary loop state `α` under a persistent
    context `C` (invariants, code resources, `concMode`). -/
theorem mtWp_loeb_param {α : Sort _} {onExit : ProcessOutcome → Prop} {E : Mask}
    {C : SepProp} [hc : SepPersistent C] {pc : α → BitVec 64} {P : α → SepProp}
    (h : ∀ x, (C ∗ ▷ (□ (∀ₛ y, P y -∗ MtWp onExit E (pc y))) ∗ P x) ⊢ MtWp onExit E (pc x)) :
    ∀ x, (C ∗ P x) ⊢ MtWp onExit E (pc x) := by
  have hbox : emp ⊢ □ (∀ₛ x, C -∗ P x -∗ MtWp onExit E (pc x)) := by
    refine loeb_pers ?_
    refine sepForall_intro fun x => sepImp_intro (sepImp_intro ?_)
    have hCdup : C ⊢ C ∗ C := by
      have hdup := pers_dup_box C
      rw [pers_eq_self C] at hdup
      exact Entails.of_eq hdup
    have hIH : (▷ (□ (∀ₛ y, C -∗ P y -∗ MtWp onExit E (pc y))) ∗ C) ⊢
        ▷ (□ (∀ₛ y, P y -∗ MtWp onExit E (pc y))) := by
      have hCbox : C ⊢ ▷ (□ C) := (Entails.of_eq (pers_eq_self C).symm).trans (later_intro (□ C))
      refine (sepConj_mono_right _ hCbox).trans ?_
      refine (Entails.of_eq (later_sep _ _).symm).trans (later_mono ?_)
      refine (Entails.of_eq (pers_sepConj _ _).symm).trans (pers_mono ?_)
      refine sepForall_intro fun y => sepImp_intro ?_
      refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
      refine (sepConj_mono_left _ (sepForall_elim _ y)).trans ?_
      refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
      exact (sepConj_mono_left _ (sepImp_mp _ _)).trans (sepImp_mp _ _)
    refine (sepConj_mono_left (P x) (sepConj_mono_right _ hCdup)).trans ?_
    refine (sepConj_mono_left (P x) (Entails.of_eq (sepConj_assoc _ _ _).symm)).trans ?_
    refine (sepConj_mono_left (P x) (sepConj_mono_left C hIH)).trans ?_
    refine (sepConj_mono_left (P x) (Entails.of_eq (sepConj_comm _ C))).trans ?_
    refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
    exact h x
  intro x
  refine (Entails.of_eq (emp_sepConj _).symm).trans ?_
  refine (sepConj_mono_left _ (hbox.trans (pers_elim _))).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
  refine (sepConj_mono_left _ ((sepConj_mono_left _ (sepForall_elim _ x)).trans (sepImp_mp _ _))).trans ?_
  exact sepImp_mp _ _

/-- PC-indexed Löb induction for `MtWp` under a persistent context `C`. -/
theorem mtWp_loeb_entails {onExit : ProcessOutcome → Prop} {E : Mask}
    {C : SepProp} [SepPersistent C] {P : BitVec 64 → SepProp}
    (h : ∀ pc, (C ∗ ▷ (□ (∀ₛ pc', P pc' -∗ MtWp onExit E pc')) ∗ P pc) ⊢ MtWp onExit E pc) :
    ∀ pc, (C ∗ P pc) ⊢ MtWp onExit E pc :=
  mtWp_loeb_param (pc := id) h

/-- Single-PC Löb induction for `MtWp` under a persistent context `C` (spinlock / self-loop). -/
theorem mtWp_loeb_at_entails {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {C P : SepProp} [SepPersistent C]
    (h : (C ∗ ▷ (□ (P -∗ MtWp onExit E pc)) ∗ P) ⊢ MtWp onExit E pc) :
    (C ∗ P) ⊢ MtWp onExit E pc := by
  refine mtWp_loeb_param (α := Unit) (pc := fun _ => pc) (P := fun _ => P) (fun _ => ?_) ()
  refine (sepConj_mono_right C (sepConj_mono_left P (later_mono (pers_mono ?_)))).trans h
  exact sepForall_elim _ ()

/-- Empty-spatial-context Löb induction in `EnvsEntails`: introduces a persistent guarded
    induction hypothesis `name : ▷ Q` directly into `Δp`. -/
theorem ipm_loeb_empty (name : String := "ih") {Δp : Env SepProp} {Q : SepProp}
    (h : EnvsEntails (Env.mkNode Δp (.leaf name (▷ Q))) .empty Q) :
    EnvsEntails Δp .empty Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp, Env.interp] at h
  change (□ (Δp.interp ∗ ▷ Q) ∗ emp) ⊢ Q at h
  rw [sepConj_emp] at h
  change (□ Δp.interp ∗ emp) ⊢ Q
  rw [sepConj_emp]
  have hbox : emp ⊢ □ (□ Δp.interp -∗ Q) := by
    refine loeb_pers ?_
    refine sepImp_intro ?_
    have hdup : □ Δp.interp ⊢ □ Δp.interp ∗ □ Δp.interp := Entails.of_eq (pers_dup_box Δp.interp)
    have hIH : (▷ (□ (□ Δp.interp -∗ Q)) ∗ □ Δp.interp) ⊢ □ (▷ Q) := by
      refine (sepConj_mono_right _ ((Entails.of_eq (pers_idem Δp.interp).symm).trans (later_intro _))).trans ?_
      refine (Entails.of_eq (later_sep _ _).symm).trans ?_
      refine (later_mono ((Entails.of_eq (pers_sepConj _ _).symm).trans (pers_mono (sepImp_mp _ _)))).trans ?_
      exact Entails.of_eq (later_pers Q)
    refine (sepConj_mono_right _ hdup).trans ?_
    refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
    refine (sepConj_mono_left _ hIH).trans ?_
    refine (Entails.of_eq (sepConj_comm _ _)).trans ?_
    exact (Entails.of_eq (pers_sepConj Δp.interp (▷ Q)).symm).trans h
  refine (Entails.of_eq (emp_sepConj _).symm).trans ?_
  exact (sepConj_mono_left _ (hbox.trans (pers_elim _))).trans (sepImp_mp _ _)

/-- General Iris Löb induction in `EnvsEntails`: introduces a persistent guarded induction
    hypothesis `name : ▷ (Δs.interp -∗ Q)` into `Δp` while keeping `Δp` and `Δs` intact. -/
theorem ipm_loeb (name : String := "ih") {Δp Δs : Env SepProp} {Q : SepProp}
    (h : EnvsEntails (Env.mkNode Δp (.leaf name (▷ (Δs.interp -∗ Q)))) Δs Q) :
    EnvsEntails Δp Δs Q := by
  have h' : EnvsEntails Δp .empty (Δs.interp -∗ Q) := by
    refine ipm_loeb_empty name ?_
    unfold EnvsEntails at h ⊢
    change (□ (Δp.mkNode (.leaf name (▷ (Δs.interp -∗ Q)))).interp ∗ emp) ⊢ Δs.interp -∗ Q
    rw [sepConj_emp]
    exact sepImp_intro h
  unfold EnvsEntails at h' ⊢
  change (□ Δp.interp ∗ emp) ⊢ Δs.interp -∗ Q at h'
  rw [sepConj_emp] at h'
  change (□ Δp.interp ∗ Δs.interp) ⊢ Q
  exact (sepConj_mono_left Δs.interp h').trans (sepImp_mp Δs.interp Q)

/-! ### 3b. Invariant Allocation (`ipm_inv_alloc`, `ipm_inv_alloc_now`) -/

/-- Allocate an invariant `inv N.mask I` from `▷ I` (defaults `E := Mask.top`; usable with
    `ipm have mod pers hInv consuming hI by ipm_inv_alloc N I`). -/
theorem ipm_inv_alloc (N : Namespace) (I : SepProp) (E : Mask := Mask.top) [Objective I] :
    (▷ I) ⊢ |={E,E}=> inv N.mask I :=
  inv_alloc N E I

/-- Allocate an invariant `inv N.mask I` directly from `I` (defaults `E := Mask.top`; usable with
    `ipm have mod pers hInv consuming hI by ipm_inv_alloc_now N I`). -/
theorem ipm_inv_alloc_now (N : Namespace) (I : SepProp) (E : Mask := Mask.top) [Objective I] :
    I ⊢ |={E,E}=> inv N.mask I :=
  inv_alloc_now N E I

/-- Backward-chaining invariant allocation from `▷ I` into any `ElimFupd Q E` goal
    (infers `E` from `Q`; usable with `ipm goal apply by ipm_inv_alloc_into N I`). -/
theorem ipm_inv_alloc_into (N : Namespace) (I : SepProp) {E : Mask} {Q : SepProp}
    [Objective I] [ElimFupd Q E] :
    ((▷ I) ∗ (inv N.mask I -∗ Q)) ⊢ Q :=
  (sepConj_mono_left _ (inv_alloc N E I)).trans
    ((fupd_frame_r E E _ _).trans
      ((fupd_mono ((Entails.of_eq (sepConj_comm _ _)).trans (sepImp_mp _ _))).trans ElimFupd.elim_fupd))

/-- Backward-chaining invariant allocation from `I` into any `ElimFupd Q E` goal
    (infers `E` from `Q`; usable with `ipm goal apply by ipm_inv_alloc_now_into N I`). -/
theorem ipm_inv_alloc_now_into (N : Namespace) (I : SepProp) {E : Mask} {Q : SepProp}
    [Objective I] [ElimFupd Q E] :
    (I ∗ (inv N.mask I -∗ Q)) ⊢ Q :=
  (sepConj_mono_left _ (later_intro I)).trans (ipm_inv_alloc_into N I)

/-! ### 3c. Invariant Opening Around Atomic Steps & Fancy Updates (`ipm_inv_open*`) -/

/-- Open an invariant `inv N I` around an atomic `WpOneStep` step, automatically closing `▷ I`
    afterwards (usable with `ipm goal apply by ipm_inv_open I hsub`). -/
theorem ipm_inv_open {onExit : ProcessOutcome → Prop} {N E : Mask} {pc : BitVec 64}
    (I : SepProp) [Objective I] {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E) :
    (inv N I ∗ ((▷ I) -∗ WpOneStep onExit (Mask.diff E N) pc (fun opc => (▷ I) ∗ Post opc))) ⊢
      WpOneStep onExit E pc Post :=
  WpOneStep.inv_open hsub

/-- Open a timeless invariant `inv N I` around an atomic `WpOneStep` step without `▷`,
    automatically closing `I` afterwards (usable with `ipm goal apply by ipm_inv_open_timeless I hsub`). -/
theorem ipm_inv_open_timeless {onExit : ProcessOutcome → Prop} {N E : Mask} {pc : BitVec 64}
    (I : SepProp) [Objective I] [SepTimeless I] {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E) :
    (inv N I ∗ (I -∗ WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc))) ⊢
      WpOneStep onExit E pc Post :=
  WpOneStep.inv_open_timeless hsub

/-- Namespace-specialized `ipm_inv_open` at `Mask.top` (no manual `Mask.sub` proof needed). -/
theorem ipm_inv_open_ns (N : Namespace) (I : SepProp) [Objective I]
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Post : Option (BitVec 64) → SepProp} :
    (inv N.mask I ∗
      ((▷ I) -∗ WpOneStep onExit (Mask.diff Mask.top N.mask) pc (fun opc => (▷ I) ∗ Post opc))) ⊢
      WpOneStep onExit Mask.top pc Post :=
  WpOneStep.inv_open N.sub_top

/-- Namespace-specialized `ipm_inv_open_timeless` at `Mask.top` (no manual `Mask.sub` proof needed). -/
theorem ipm_inv_open_timeless_ns (N : Namespace) (I : SepProp) [Objective I] [SepTimeless I]
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Post : Option (BitVec 64) → SepProp} :
    (inv N.mask I ∗
      (I -∗ WpOneStep onExit (Mask.diff Mask.top N.mask) pc (fun opc => I ∗ Post opc))) ⊢
      WpOneStep onExit Mask.top pc Post :=
  WpOneStep.inv_open_timeless N.sub_top

/-- Open an invariant `inv N I` around a mask-preserving fancy update (e.g. a ghost-state
    transition), closing `▷ I` before returning `Q` into any `ElimFupd Q E` goal. -/
theorem ipm_fupd_inv_open {N E : Mask} (I : SepProp) {Q : SepProp} [Objective I] [ElimFupd Q E]
    (hsub : Mask.sub N E) :
    (inv N I ∗ ((▷ I) -∗ |={Mask.diff E N,Mask.diff E N}=> ((▷ I) ∗ Q))) ⊢ Q := by
  refine (sepConj_mono_left _ (inv_acc N E hsub I)).trans ?_
  refine (fupd_frame_r E (Mask.diff E N) _ _).trans ?_
  refine (fupd_elim ?_).trans ElimFupd.elim_fupd
  -- `(▷ I ∗ close) ∗ body ⊢ close ∗ (body ∗ ▷ I)`
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (Entails.of_eq (sepConj_comm (▷ I) _)).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (sepConj_mono_right _ (sepImp_mp _ _)).trans ?_
  refine (fupd_frame_l (Mask.diff E N) (Mask.diff E N) _ _).trans (fupd_elim ?_)
  refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
  refine (sepConj_mono_left _ (sepImp_mp _ _)).trans ?_
  exact (fupd_frame_r (Mask.diff E N) E emp Q).trans (fupd_mono (Entails.of_eq (emp_sepConj Q)))

/-- Timeless variant of `ipm_fupd_inv_open`: opens `inv N I` without `▷`, closes `I`, and
    eliminates directly into any `ElimFupd Q E` goal. -/
theorem ipm_fupd_inv_open_timeless {N E : Mask} (I : SepProp) {Q : SepProp}
    [Objective I] [SepTimeless I] [ElimFupd Q E] (hsub : Mask.sub N E) :
    (inv N I ∗ (I -∗ |={Mask.diff E N,Mask.diff E N}=> (I ∗ Q))) ⊢ Q := by
  refine (sepConj_mono_left _ (inv_acc_timeless N E hsub I)).trans ?_
  refine (fupd_frame_r E (Mask.diff E N) _ _).trans ?_
  refine (fupd_elim ?_).trans ElimFupd.elim_fupd
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (Entails.of_eq (sepConj_comm I _)).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (sepConj_mono_right _ (sepImp_mp _ _)).trans ?_
  refine (fupd_frame_l (Mask.diff E N) (Mask.diff E N) _ _).trans (fupd_elim ?_)
  refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
  refine (sepConj_mono_left _ (sepImp_mp _ _)).trans ?_
  exact (fupd_frame_r (Mask.diff E N) E emp Q).trans (fupd_mono (Entails.of_eq (emp_sepConj Q)))

/-! ### 3d. Atomic Step & Sequential Bridge Combinators (`ipm_mtWp_step*`, `ipm_reaches_to_mtWp`) -/

/-- Combine a single atomic step `WpOneStep` with its continuation into `MtWp`
    (usable with `ipm goal apply by ipm_mtWp_step`). -/
theorem ipm_mtWp_step {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {Post : Option (BitVec 64) → SepProp} :
    (WpOneStep onExit E pc Post ∗
      (∀ₛ opc, Post opc -∗ match opc with | some pc' => MtWp onExit E pc' | none => emp)) ⊢
      MtWp onExit E pc :=
  WpOneStep.bind_mtWp

/-- Combine a single atomic step `WpOneStep` with a `▷`-guarded continuation into `MtWp`,
    stripping one `▷` across the step (usable with `ipm goal apply by ipm_mtWp_step_later`). -/
theorem ipm_mtWp_step_later {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {Post : Option (BitVec 64) → SepProp} :
    (WpOneStep onExit E pc Post ∗
      (▷ (∀ₛ opc, Post opc -∗ match opc with | some pc' => MtWp onExit E pc' | none => emp))) ⊢
      MtWp onExit E pc :=
  wpOneStep_bind_mtWp_later

/-- Convenience rule for a non-exiting `WpOneStep` (`fun opc => ⌜opc = some nextPc⌝ ∗ P'`)
    stepping into `MtWp onExit E nextPc` while stripping one `▷` from the continuation. -/
theorem ipm_mtWp_step_some {onExit : ProcessOutcome → Prop} {E : Mask} {pc nextPc : BitVec 64}
    {P' : SepProp} :
    (WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ P') ∗
      (▷ (P' -∗ MtWp onExit E nextPc))) ⊢
      MtWp onExit E pc := by
  refine (sepConj_mono_right _ (later_mono ?_)).trans wpOneStep_bind_mtWp_later
  refine sepForall_intro fun opc => sepImp_intro ?_
  refine (Entails.of_eq (sepConj_comm _ _)).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine pure_sepConj_elim_left fun hopc => ?_
  subst hopc
  exact (Entails.of_eq (sepConj_comm _ _)).trans (sepImp_mp _ _)

/-- Convenience rule for an exiting `WpOneStep` (`fun opc => ⌜opc = none⌝`) closing `MtWp`. -/
theorem ipm_mtWp_step_none {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64} :
    WpOneStep onExit E pc (fun opc => ⌜opc = none⌝) ⊢ MtWp onExit E pc := by
  refine (WpOneStep.mono fun opc => ?_).trans WpOneStep.to_mtWp
  refine pure_elim fun hopc => ?_
  subst hopc
  exact Entails.refl emp

/-- Lift any single-threaded `Reaches` proof directly into `MtWp` at `Mask.top`
    (usable with `ipm goal apply by ipm_reaches_to_mtWp hr`). -/
theorem ipm_reaches_to_mtWp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hr : Reaches onExit pc P post) :
    (concMode ∗ P ∗ (∀ₛ pc', post pc' -∗ MtWp onExit Mask.top pc')) ⊢
      MtWp onExit Mask.top pc :=
  Reaches.to_mtWp hr

/-- Lift a first-class `WpAt` proposition directly into `MtWp` at `Mask.top`
    (usable with `ipm goal apply by ipm_wpAt_to_mtWp post`). -/
theorem ipm_wpAt_to_mtWp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (post : BitVec 64 → SepProp) :
    (concMode ∗ WpAt onExit pc post ∗ (∀ₛ pc', post pc' -∗ MtWp onExit Mask.top pc')) ⊢
      MtWp onExit Mask.top pc :=
  Reaches.to_mtWp (reaches_of_wpAt (Entails.refl _))

/-! ### 3e. `EnvsEntails` Combinators for Concurrent Proofs -/

namespace EnvsEntails

/-- Introduce a mask-preserving fancy update `|={E,E}=> Q` in the goal. -/
theorem fupd_intro {Δp Δs : Env SepProp} {E : Mask} {Q : SepProp}
    (h : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs (|={E,E}=> Q) :=
  h.trans (AtomSep.fupd_intro E Q)

/-- Eliminate a mask-changing fancy update `|={E1,E2}=> P` from a spatial hypothesis into a
    `|={E1,E3}=> Q` goal, updating the goal's starting mask from `E1` to `E2`. -/
theorem elim_spatial_fupd_mask (name : String) {Δp Δs Δs' : Env SepProp}
    {E1 E2 E3 : Mask} {P Q : SepProp}
    (hpull : Δs.interp = (|={E1,E2}=> P) ∗ Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P)) (|={E2,E3}=> Q)) :
    EnvsEntails Δp Δs (|={E1,E3}=> Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs'.interp ∗ P)) ⊢ |={E2,E3}=> Q at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ |={E1,E3}=> Q
  rw [hpull]
  rw [sepConj_left_comm (□ Δp.interp) (|={E1,E2}=> P) Δs'.interp]
  refine (fupd_frame_r E1 E2 P (□ Δp.interp ∗ Δs'.interp)).trans (fupd_elim ?_)
  rw [sepConj_left_comm P (□ Δp.interp) Δs'.interp, sepConj_comm P Δs'.interp]
  exact h

/-- Eliminate a mask-changing fancy update `|={E1,E2}=> P` from a spatial hypothesis into a
    `WpOneStep onExit E1 pc Post` goal, shifting the step mask to `E2` with a closing update
    `|={E2,E1}=> Post opc` in the postcondition. -/
theorem wpOneStep_fupd_open (name : String) {onExit : ProcessOutcome → Prop}
    {Δp Δs Δs' : Env SepProp} {E1 E2 : Mask} {pc : BitVec 64} {P : SepProp}
    {Post : Option (BitVec 64) → SepProp}
    (hpull : Δs.interp = (|={E1,E2}=> P) ∗ Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P))
           (WpOneStep onExit E2 pc (fun opc => |={E2,E1}=> Post opc))) :
    EnvsEntails Δp Δs (WpOneStep onExit E1 pc Post) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs'.interp ∗ P)) ⊢
    WpOneStep onExit E2 pc (fun opc => |={E2,E1}=> Post opc) at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ WpOneStep onExit E1 pc Post
  rw [hpull]
  rw [sepConj_left_comm (□ Δp.interp) (|={E1,E2}=> P) Δs'.interp]
  refine (fupd_frame_r E1 E2 P (□ Δp.interp ∗ Δs'.interp)).trans ?_
  refine (fupd_mono ?_).trans WpOneStep.fupd_open
  rw [sepConj_left_comm P (□ Δp.interp) Δs'.interp, sepConj_comm P Δs'.interp]
  exact h

/-- Introduce `▷ Q` in the goal without stripping hypotheses. -/
theorem later_intro {Δp Δs : Env SepProp} {Q : SepProp}
    (h : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs (▷ Q) :=
  h.trans (AtomSep.later_intro Q)

/-- Strip one outer `▷` from the goal `▷ Q` AND from every `▷`-guarded hypothesis in `Δp` and
    `Δs` automatically via `EnvStripLater` (equivalent to Iris `iNext`). -/
theorem later_intro_env {Δp Δp' Δs Δs' : Env SepProp} {Q : SepProp}
    [hp : EnvStripLater Δp Δp'] [hs : EnvStripLater Δs Δs']
    (h : EnvsEntails Δp' Δs' Q) :
    EnvsEntails Δp Δs (▷ Q) := by
  unfold EnvsEntails at h ⊢
  change (□ Δp'.interp ∗ Δs'.interp) ⊢ Q at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ ▷ Q
  have hp' : □ Δp.interp ⊢ ▷ (□ Δp'.interp) :=
    (pers_mono hp.env_strip_later).trans (Entails.of_eq (later_pers Δp'.interp).symm)
  exact (sepConj_mono hp' hs.env_strip_later).trans
    ((Entails.of_eq (later_sep _ _).symm).trans (later_mono h))

/-- Strip one outer `▷` from a named spatial hypothesis and the goal `▷ Q` simultaneously. -/
theorem elim_spatial_later (name : String) {Δp Δs Δs' : Env SepProp} {P Q : SepProp}
    (hpull : Δs.interp = (▷ P) ∗ Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P)) Q) :
    EnvsEntails Δp Δs (▷ Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs'.interp ∗ P)) ⊢ Q at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ ▷ Q
  rw [hpull]
  refine (sepConj_mono (AtomSep.later_intro _)
    (sepConj_mono_right (▷ P) (AtomSep.later_intro Δs'.interp))).trans ?_
  refine (sepConj_mono_right _ (Entails.of_eq (later_sep P Δs'.interp).symm)).trans ?_
  refine (Entails.of_eq (later_sep _ _).symm).trans (later_mono ?_)
  rw [sepConj_comm P Δs'.interp]
  exact h

/-- Frame a `▷`-guarded spatial hypothesis `▷ R` across a `WpOneStep` goal, stripping its `▷`
    inside the postcondition `fun opc => Post opc ∗ R`. -/
theorem wpOneStep_later_frame {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {Δp Δs Δs' : Env SepProp} {R : SepProp} {Post : Option (BitVec 64) → SepProp}
    (hpull : Δs.interp = (▷ R) ∗ Δs'.interp)
    (h : EnvsEntails Δp Δs' (WpOneStep onExit E pc Post)) :
    EnvsEntails Δp Δs (WpOneStep onExit E pc (fun opc => Post opc ∗ R)) := by
  unfold EnvsEntails at h ⊢
  change (□ Δp.interp ∗ Δs'.interp) ⊢ WpOneStep onExit E pc Post at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ WpOneStep onExit E pc (fun opc => Post opc ∗ R)
  rw [hpull]
  rw [sepConj_left_comm (□ Δp.interp) (▷ R) Δs'.interp, sepConj_comm (▷ R) _]
  exact (sepConj_mono_left (▷ R) h).trans (WpOneStep.later_frame R)

/-- Allocate an invariant `inv N.mask I` from a `▷ I` subgoal on `Δs1`, placing `inv N.mask I`
    into the persistent context `Δp` for the remaining `Δs2` continuation under any `ElimFupd Q E`. -/
theorem inv_alloc (N : Namespace) (name : String) {E : Mask}
    {Δp Δs Δs1 Δs2 : Env SepProp} {I Q : SepProp}
    [Objective I] [ElimFupd Q E]
    (hsplit : Δs.interp = Δs1.interp ∗ Δs2.interp)
    (hI : EnvsEntails Δp Δs1 (▷ I))
    (hcont : EnvsEntails (Env.mkNode Δp (.leaf name (inv N.mask I))) Δs2 Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hI hcont ⊢
  rw [Env.interp_mkNode, Env.interp] at hcont
  change (□ Δp.interp ∗ Δs1.interp) ⊢ ▷ I at hI
  change (□ (Δp.interp ∗ inv N.mask I) ∗ Δs2.interp) ⊢ Q at hcont
  change (□ Δp.interp ∗ Δs.interp) ⊢ Q
  rw [hsplit]
  have hdup : □ Δp.interp ⊢ □ Δp.interp ∗ □ Δp.interp := Entails.of_eq (pers_dup_box Δp.interp)
  refine (sepConj_mono_left _ hdup).trans ?_
  rw [sepConj_interleave]
  refine (sepConj_mono_left _ (hI.trans (AtomSep.inv_alloc N E I))).trans ?_
  refine (fupd_frame_r E E _ _).trans ((fupd_mono ?_).trans ElimFupd.elim_fupd)
  refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
  refine (sepConj_mono_left _ ?_).trans hcont
  rw [sepConj_comm (inv N.mask I) (□ Δp.interp), pers_sepConj, pers_eq_self (inv N.mask I)]
  exact Entails.refl _

/-- Allocate an invariant `inv N.mask I` from an `I` subgoal on `Δs1`, placing `inv N.mask I` into
    `Δp` for the `Δs2` continuation under any `ElimFupd Q E`. -/
theorem inv_alloc_now (N : Namespace) (name : String) {E : Mask}
    {Δp Δs Δs1 Δs2 : Env SepProp} {I Q : SepProp}
    [Objective I] [ElimFupd Q E]
    (hsplit : Δs.interp = Δs1.interp ∗ Δs2.interp)
    (hI : EnvsEntails Δp Δs1 I)
    (hcont : EnvsEntails (Env.mkNode Δp (.leaf name (inv N.mask I))) Δs2 Q) :
    EnvsEntails Δp Δs Q :=
  inv_alloc N name hsplit (later_intro hI) hcont

/-- Open a persistent invariant `inv N I` from `Δp` around an atomic `WpOneStep` goal, placing
    `▷ I` into `Δs` and requiring `▷ I` to be restored in the postcondition. -/
theorem inv_open_pers (name : String) {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc : BitVec 64} {Δp Δp' Δs : Env SepProp} {I : SepProp} [Objective I]
    {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E)
    (hpull : Δp.interp = inv N I ∗ Δp'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs (.leaf name (▷ I)))
           (WpOneStep onExit (Mask.diff E N) pc (fun opc => (▷ I) ∗ Post opc))) :
    EnvsEntails Δp Δs (WpOneStep onExit E pc Post) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs.interp ∗ ▷ I)) ⊢
    WpOneStep onExit (Mask.diff E N) pc (fun opc => (▷ I) ∗ Post opc) at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ WpOneStep onExit E pc Post
  have hdup : □ Δp.interp ⊢ inv N I ∗ □ Δp.interp := by
    refine (Entails.of_eq (pers_dup_box Δp.interp)).trans ?_
    refine sepConj_mono_left _ ?_
    rw [hpull]
    exact (pers_elim _).trans (sepConj_elim_left _ _)
  refine (sepConj_mono_left _ hdup).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (sepConj_mono_right (inv N I) ?_).trans (WpOneStep.inv_open hsub)
  refine sepImp_intro ?_
  rw [sepConj_assoc]
  exact h

/-- Open a timeless persistent invariant `inv N I` from `Δp` around an atomic `WpOneStep` goal,
    placing `I` (without `▷`) into `Δs` and requiring `I` to be restored in the postcondition. -/
theorem inv_open_timeless_pers (name : String) {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc : BitVec 64} {Δp Δp' Δs : Env SepProp} {I : SepProp} [Objective I] [SepTimeless I]
    {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E)
    (hpull : Δp.interp = inv N I ∗ Δp'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs (.leaf name I))
           (WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc))) :
    EnvsEntails Δp Δs (WpOneStep onExit E pc Post) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs.interp ∗ I)) ⊢
    WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc) at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ WpOneStep onExit E pc Post
  have hdup : □ Δp.interp ⊢ inv N I ∗ □ Δp.interp := by
    refine (Entails.of_eq (pers_dup_box Δp.interp)).trans ?_
    refine sepConj_mono_left _ ?_
    rw [hpull]
    exact (pers_elim _).trans (sepConj_elim_left _ _)
  refine (sepConj_mono_left _ hdup).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (sepConj_mono_right (inv N I) ?_).trans (WpOneStep.inv_open_timeless hsub)
  refine sepImp_intro ?_
  rw [sepConj_assoc]
  exact h

/-- Open any (possibly non-timeless) persistent invariant `inv N I` from `Δp` around an atomic
    `WpOneStep` goal by consuming a later credit `lc 1` from `Δs`, placing `I` (without `▷`) into
    `Δs'` and requiring `I` to be restored in the postcondition. -/
theorem inv_open_lc_pers (name : String) {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc : BitVec 64} {Δp Δp' Δs Δs' : Env SepProp} {I : SepProp} [Objective I]
    {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E)
    (hpull : Δp.interp = inv N I ∗ Δp'.interp)
    (hlc : Δs.interp = lc 1 ∗ Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name I))
           (WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc))) :
    EnvsEntails Δp Δs (WpOneStep onExit E pc Post) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs'.interp ∗ I)) ⊢
    WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc) at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ WpOneStep onExit E pc Post
  rw [hlc]
  have hdup : □ Δp.interp ⊢ inv N I ∗ □ Δp.interp := by
    refine (Entails.of_eq (pers_dup_box Δp.interp)).trans ?_
    refine sepConj_mono_left _ ?_
    rw [hpull]
    exact (pers_elim _).trans (sepConj_elim_left _ _)
  refine (sepConj_mono_left _ hdup).trans ?_
  have hperm : ((inv N I ∗ □ Δp.interp) ∗ (lc 1 ∗ Δs'.interp)) ⊢
      (inv N I ∗ lc 1 ∗ (□ Δp.interp ∗ Δs'.interp)) :=
    Entails.of_eq (by
      calc ((inv N I ∗ □ Δp.interp) ∗ (lc 1 ∗ Δs'.interp))
          = (inv N I ∗ (□ Δp.interp ∗ (lc 1 ∗ Δs'.interp))) := sepConj_assoc _ _ _
        _ = (inv N I ∗ ((□ Δp.interp ∗ lc 1) ∗ Δs'.interp)) := by rw [sepConj_assoc (□ Δp.interp)]
        _ = (inv N I ∗ ((lc 1 ∗ □ Δp.interp) ∗ Δs'.interp)) := by rw [sepConj_comm (□ Δp.interp) (lc 1)]
        _ = (inv N I ∗ lc 1 ∗ (□ Δp.interp ∗ Δs'.interp)) := by rw [sepConj_assoc (lc 1)])
  refine hperm.trans ((sepConj_mono_right (inv N I) (sepConj_mono_right (lc 1) ?_)).trans (WpOneStep.inv_open_lc hsub))
  refine sepImp_intro ?_
  rw [sepConj_assoc]
  exact h

/-- Strip one outer `▷` from a hypothesis `▷ P` into any `ElimFupd Q E` goal by consuming a later
    credit `lc 1` (works for arbitrary non-timeless `P : SepProp`). -/
theorem elim_later_lc (name : String) {E : Mask} {Δp Δs Δs' : Env SepProp} {P Q : SepProp}
    [ElimFupd Q E]
    (hpull : Δs.interp = (lc 1 ∗ ▷ P) ∗ Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  change (□ Δp.interp ∗ (Δs'.interp ∗ P)) ⊢ Q at h
  change (□ Δp.interp ∗ Δs.interp) ⊢ Q
  rw [hpull]
  refine (sepConj_mono_right _ (sepConj_mono_left _ (lc_elim_later E P))).trans ?_
  refine (sepConj_mono_right _ (fupd_frame_r E E P Δs'.interp)).trans ?_
  refine (fupd_frame_l E E (□ Δp.interp) (P ∗ Δs'.interp)).trans ?_
  refine (fupd_mono ?_).trans ElimFupd.elim_fupd
  rw [sepConj_comm P Δs'.interp]
  exact h

/-- Take a single atomic `WpOneStep` in `EnvsEntails` while automatically stripping one outer `▷`
    from every `▷`-guarded hypothesis in `Δp` and the framed remainder `Δs2` via `EnvStripLater`. -/
theorem mtWp_step_later (name : String := "hstep") {onExit : ProcessOutcome → Prop}
    {E : Mask} {pc : BitVec 64}
    {Δp Δp' Δs Δs1 Δs2 Δs2' : Env SepProp} {Post : Option (BitVec 64) → SepProp}
    [hp : EnvStripLater Δp Δp'] [hs : EnvStripLater Δs2 Δs2']
    (hsplit : Δs.interp = Δs1.interp ∗ Δs2.interp)
    (hstep : EnvsEntails Δp Δs1 (WpOneStep onExit E pc Post))
    (hcont : ∀ opc, EnvsEntails Δp' (Env.mkNode Δs2' (.leaf name (Post opc)))
      (match opc with | some pc' => MtWp onExit E pc' | none => emp)) :
    EnvsEntails Δp Δs (MtWp onExit E pc) := by
  unfold EnvsEntails at hstep hcont ⊢
  change (□ Δp.interp ∗ Δs1.interp) ⊢ WpOneStep onExit E pc Post at hstep
  change (□ Δp.interp ∗ Δs.interp) ⊢ MtWp onExit E pc
  rw [hsplit]
  have hdup : □ Δp.interp ⊢ □ Δp.interp ∗ □ Δp.interp := Entails.of_eq (pers_dup_box Δp.interp)
  refine (sepConj_mono_left _ hdup).trans ?_
  rw [sepConj_interleave]
  have hp' : □ Δp.interp ⊢ ▷ (□ Δp'.interp) :=
    (pers_mono hp.env_strip_later).trans (Entails.of_eq (later_pers Δp'.interp).symm)
  have hrest : (□ Δp.interp ∗ Δs2.interp) ⊢ ▷ (□ Δp'.interp ∗ Δs2'.interp) :=
    (sepConj_mono hp' hs.env_strip_later).trans (Entails.of_eq (later_sep _ _).symm)
  refine (sepConj_mono hstep hrest).trans ?_
  refine (WpOneStep.later_frame _).trans ?_
  refine (WpOneStep.mono fun opc => ?_).trans WpOneStep.to_mtWp
  have hc := hcont opc
  rw [Env.interp_mkNode, Env.interp] at hc
  change (□ Δp'.interp ∗ (Δs2'.interp ∗ Post opc)) ⊢ _ at hc
  rw [sepConj_comm (Post opc) _, sepConj_assoc]
  exact hc

/-- Take a single atomic `WpOneStep` in `EnvsEntails` without stripping `▷`. -/
theorem mtWp_step (name : String := "hstep") {onExit : ProcessOutcome → Prop}
    {E : Mask} {pc : BitVec 64}
    {Δp Δs Δs1 Δs2 : Env SepProp} {Post : Option (BitVec 64) → SepProp}
    (hsplit : Δs.interp = Δs1.interp ∗ Δs2.interp)
    (hstep : EnvsEntails Δp Δs1 (WpOneStep onExit E pc Post))
    (hcont : ∀ opc, EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (Post opc)))
      (match opc with | some pc' => MtWp onExit E pc' | none => emp)) :
    EnvsEntails Δp Δs (MtWp onExit E pc) := by
  unfold EnvsEntails at hstep hcont ⊢
  change (□ Δp.interp ∗ Δs1.interp) ⊢ WpOneStep onExit E pc Post at hstep
  change (□ Δp.interp ∗ Δs.interp) ⊢ MtWp onExit E pc
  rw [hsplit]
  have hdup : □ Δp.interp ⊢ □ Δp.interp ∗ □ Δp.interp := Entails.of_eq (pers_dup_box Δp.interp)
  refine (sepConj_mono_left _ hdup).trans ?_
  rw [sepConj_interleave]
  refine (sepConj_mono_left _ hstep).trans ?_
  refine (WpOneStep.frame_r _).trans ?_
  refine (WpOneStep.mono fun opc => ?_).trans WpOneStep.to_mtWp
  have hc := hcont opc
  rw [Env.interp_mkNode, Env.interp] at hc
  change (□ Δp.interp ∗ (Δs2.interp ∗ Post opc)) ⊢ _ at hc
  rw [sepConj_comm (Post opc) _, sepConj_assoc]
  exact hc

/-- Call any sequential `Reaches` proof directly inside a concurrent `MtWp` goal at `Mask.top`
    when `concMode` is present in `Δp`. -/
theorem reaches_to_mtWp (name : String := "hpost")
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Δp Δp' Δs Δs1 Δs2 : Env SepProp} {P : SepProp} {post : BitVec 64 → SepProp}
    (hconc : Δp.interp = concMode ∗ Δp'.interp)
    (hsplit : Δs.interp = Δs1.interp ∗ Δs2.interp)
    (hr : Reaches onExit pc P post)
    (hpre : EnvsEntails Δp Δs1 P)
    (hcont : ∀ pc', EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (post pc')))
      (MtWp onExit Mask.top pc')) :
    EnvsEntails Δp Δs (MtWp onExit Mask.top pc) := by
  unfold EnvsEntails at hpre hcont ⊢
  change (□ Δp.interp ∗ Δs1.interp) ⊢ P at hpre
  change (□ Δp.interp ∗ Δs.interp) ⊢ MtWp onExit Mask.top pc
  rw [hsplit]
  have hdup3 : □ Δp.interp ⊢ concMode ∗ (□ Δp.interp ∗ □ Δp.interp) := by
    refine (Entails.of_eq (pers_dup_box Δp.interp)).trans ?_
    refine sepConj_mono ?_ (Entails.of_eq (pers_dup_box Δp.interp))
    rw [hconc]
    exact (pers_elim _).trans (sepConj_elim_left _ _)
  refine (sepConj_mono_left _ hdup3).trans ?_
  refine (Entails.of_eq (sepConj_assoc _ _ _)).trans ?_
  refine (sepConj_mono_right concMode ?_).trans (Reaches.to_mtWp hr)
  rw [sepConj_interleave]
  refine sepConj_mono hpre ?_
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have hc := hcont pc'
  rw [Env.interp_mkNode, Env.interp] at hc
  change (□ Δp.interp ∗ (Δs2.interp ∗ post pc')) ⊢ MtWp onExit Mask.top pc' at hc
  rw [sepConj_assoc]
  exact hc

end EnvsEntails

end AtomSep.IPM

end

/-! ## 4. Internal Smoke Checks (`ipm` Tactic Integration) -/

section SmokeChecks

open Arm64 Arm64.Process AtomSep AtomSep.IPM

private theorem smoke_elim_fupd_and_bupd (onExit : ProcessOutcome → Prop) (E : Mask)
    (pc : BitVec 64) (P Q : SepProp) (h : P ⊢ MtWp onExit E pc) :
    ((|={E,E}=> P) ∗ (|==> Q)) ⊢ MtWp onExit E pc := by
  ipm enter as [hf, hb]
  ipm update hp from hyp hf
  ipm update hq from hyp hb
  ipm goal apply by h
  ipm goal exact hp

private theorem smoke_elim_fupd_chain (E1 E3 : Mask) (P Q : SepProp)
    (h : P ⊢ |={E1,E3}=> Q) :
    (|={E1,E1}=> P) ⊢ |={E1,E3}=> Q := by
  ipm enter as hf
  ipm update hp from hyp hf
  ipm goal apply by h
  ipm goal exact hp

private theorem smoke_elim_fupd_wpOneStep (onExit : ProcessOutcome → Prop) (E : Mask)
    (pc : BitVec 64) (P : SepProp) (Post : Option (BitVec 64) → SepProp)
    (h : P ⊢ WpOneStep onExit E pc Post) :
    (|={E,E}=> P) ⊢ WpOneStep onExit E pc Post := by
  ipm enter as hf
  ipm update hp from hyp hf
  ipm goal apply by h
  ipm goal exact hp

private theorem smoke_elim_later_timeless_top (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (h : ptsTo addr .full bs ⊢ MtWp onExit Mask.top pc) :
    (▷ ptsTo addr .full bs) ⊢ MtWp onExit Mask.top pc := by
  ipm enter as hl
  ipm update hpts from hyp hl
  ipm goal apply by h
  ipm goal exact hpts

private theorem smoke_inv_alloc_and_open (onExit : ProcessOutcome → Prop) (pc nextPc : BitVec 64)
    (N : Namespace) (addr : BitVec 64) (bs : List (BitVec 8)) (R : SepProp)
    (hstep : (ptsTo addr .full bs ∗ R) ⊢
      WpOneStep onExit (Mask.diff Mask.top N.mask) pc
        (fun opc => ptsTo addr .full bs ∗ (⌜opc = some nextPc⌝ ∗ R)))
    (hnext : (inv N.mask (ptsTo addr .full bs) ∗ R) ⊢ MtWp onExit Mask.top nextPc) :
    (ptsTo addr .full bs ∗ R) ⊢ MtWp onExit Mask.top pc := by
  ipm enter as [hpts, hr]
  ipm have mod pers hInv consuming hpts by ipm_inv_alloc_now N (ptsTo addr .full bs)
  ipm goal apply by ipm_mtWp_step_some (nextPc := nextPc) (P' := R)
  ipm goal split left [hr]
  · ipm goal apply by ipm_inv_open_timeless_ns N (ptsTo addr .full bs)
    ipm goal split left []
    · ipm goal exact hInv
    · ipm intro hpts
      ipm goal apply by hstep
      ipm frame
  · refine EnvsEntails.later_intro_env ?_
    ipm intro hr
    ipm goal apply by hnext
    ipm frame

private theorem smoke_loeb_spin (onExit : ProcessOutcome → Prop) (E : Mask) (pc : BitVec 64)
    (P : SepProp)
    (hstep : P ⊢ WpOneStep onExit E pc (fun opc => ⌜opc = some pc⌝ ∗ P)) :
    P ⊢ MtWp onExit E pc := by
  ipm enter as hp
  refine ipm_loeb "ih" ?_
  ipm goal apply by ipm_mtWp_step_some (nextPc := pc) (P' := P)
  ipm goal split left [hp]
  · ipm goal apply by hstep
    ipm goal exact hp
  · refine EnvsEntails.later_intro_env ?_
    ipm goal exact ih

private theorem smoke_reaches_to_mtWp (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp)
    (hr : Reaches onExit pc P post)
    (hcont : ∀ pc', post pc' ⊢ MtWp onExit Mask.top pc') :
    (concMode ∗ P) ⊢ MtWp onExit Mask.top pc := by
  ipm enter as [pers hconc, hp]
  ipm goal apply by ipm_reaches_to_mtWp hr
  ipm goal split left []
  · ipm goal exact hconc
  · ipm goal split left [hp]
    · ipm goal exact hp
    · ipm intro pc', hpost
      ipm goal apply by hcont pc'
      ipm goal exact hpost

private theorem smoke_bupd_view_shift_into_mtWp (onExit : ProcessOutcome → Prop) (E : Mask)
    (pc : BitVec 64)
    (hcont : ∀ γ, ghostExclNat γ 42 ⊢ MtWp onExit E pc) :
    emp ⊢ MtWp onExit E pc := by
  ipm enter
  ipm update exists γ, hg by ghostExclNat_alloc 42
  ipm goal apply by hcont γ
  ipm goal exact hg

private theorem smoke_fupd_inv_open_and_wpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (N : Namespace) (γ : GName) (post : BitVec 64 → SepProp)
    (hcont : ∀ pc', (post pc' ∗ inv N.mask (ghostExclNat γ 0)) ⊢ MtWp onExit Mask.top pc') :
    (concMode ∗ ghostExclNat γ 0 ∗ WpAt onExit pc post) ⊢ MtWp onExit Mask.top pc := by
  ipm enter as [pers hconc, hg, hwp]
  ipm goal apply by ipm_inv_alloc_now_into N (ghostExclNat γ 0)
  ipm goal split left [hg]
  · ipm goal exact hg
  · ipm intro pers hInv
    ipm goal apply by ipm_fupd_inv_open_timeless (ghostExclNat γ 0) N.sub_top
    ipm goal split left []
    · ipm goal exact hInv
    · ipm intro hg
      refine EnvsEntails.fupd_intro ?_
      ipm goal split left [hg]
      · ipm goal exact hg
      · ipm goal apply by ipm_wpAt_to_mtWp post
        ipm goal split left []
        · ipm goal exact hconc
        · ipm goal split left [hwp]
          · ipm goal exact hwp
          · ipm intro pc', hpost
            ipm goal apply by hcont pc'
            ipm frame

end SmokeChecks
