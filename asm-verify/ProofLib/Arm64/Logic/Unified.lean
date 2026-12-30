/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Logic.SepProp
public import ProofLib.Arm64.Logic.Hoare

/-!
# Sealed User-Facing CPS & Concurrent `MtWp` Combinators (`ProofLib.Logic.Unified`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Logic`, `Role::Proof`,
  zero public `Iris` imports).
- **Exports**:
  CPS `twp` / `Reaches` → `AbiCallOk` & `MtWp` combinators on sealed `AtomSep.SepProp`
  (`CpsTwp`, `abiCallOk_of_cps_twp`, `abiCallOk_of_cps_twp_exact_stack`,
  `reaches_to_mtWp_frame`, `abiCallOk_to_mtWp`, `mtWp_fupd_intro`, `mtWp_step_bind`,
  `mtWp_inv_open_timeless`, `mtWp_inv_open`, `mtWp_inv_open_lc`).
-/

set_option autoImplicit false

namespace AtomSep.Unified

open Arm64 Arm64.Process

public section

section SepCombinators
open AtomSep

/-- Continuation-passing total-correctness judgment on sealed `SepProp`. -/
abbrev CpsTwp (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) : Prop := Reaches onExit pc P post

/-- Derive `AbiCallOk` directly from a continuation-passing `CpsTwp` proof. -/
theorem abiCallOk_of_cps_twp {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hcps : ∀ (rb : MachineRegs) (cap : Nat), rb.sp.toNat % 16 = 0 → spec.stackNeed ≤ cap →
      CpsTwp onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')) :
    AbiCallOk onExit entry ctx spec flavor := AbiCallOk.def_iff.mpr hcps

/-- Derive `AbiCallOk` from an exact-stack (`StackBelow rb.sp spec.stackNeed`) `CpsTwp` proof. -/
theorem abiCallOk_of_cps_twp_exact_stack {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hcps : ∀ (rb : MachineRegs), rb.sp.toNat % 16 = 0 →
      CpsTwp onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb')) :
    AbiCallOk onExit entry ctx spec flavor := AbiCallOk.of_exact_stack hcps

/-- Lift any sequential `Reaches` proof into concurrent `MtWp` at `Mask.top` with frame `R`. -/
theorem reaches_to_mtWp_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp) (hr : Reaches onExit pc P post) :
    (concMode ∗ P ∗ R ∗ (∀ₛ pc', (post pc' ∗ R) -∗ MtWp onExit Mask.top pc')) ⊢
      MtWp onExit Mask.top pc :=
  Entails.trans (Entails.of_eq (by simp only [sepConj_assoc])) (Reaches.to_mtWp (Reaches.frame R hr))

private theorem lift_ret_cont {onExit : ProcessOutcome → Prop} {retPc : BitVec 64}
    {Post : MachineRegs → SepProp} {R : SepProp} :
    ((∃ₛ rb', Post rb' ∗ R) -∗ MtWp onExit Mask.top retPc) ⊢
      (∀ₛ pc', ((⌜pc' = retPc⌝ ∗ ∃ₛ rb', Post rb') ∗ R) -∗ MtWp onExit Mask.top pc') := by
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have hre : (((∃ₛ rb', Post rb' ∗ R) -∗ MtWp onExit Mask.top retPc) ∗
      ((⌜pc' = retPc⌝ ∗ ∃ₛ rb', Post rb') ∗ R)) =
    (⌜pc' = retPc⌝ ∗ (((∃ₛ rb', Post rb' ∗ R) -∗ MtWp onExit Mask.top retPc) ∗
      ((∃ₛ rb', Post rb') ∗ R))) := by ac_rfl
  rw [hre]; refine pure_sepConj_elim_left fun hpc => ?_; subst hpc
  refine Entails.trans (sepConj_mono_right _ ?_) (sepImp_mp _ _)
  rw [sepExists_sepConj_left]; exact Entails.refl _

/-- Lift any unmodified `AbiCallOk` proof directly into `MtWp onExit Mask.top entry` with frame `R`. -/
theorem abiCallOk_to_mtWp {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor) (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap) :
    (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) -∗
        MtWp onExit Mask.top rb.x30)) ⊢ MtWp onExit Mask.top entry := by
  have hReach := (AbiCallOk.def_iff.mp hok) rb cap hsp hcap
  let Post : MachineRegs → SepProp := fun rb' =>
    ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb'
  have hK : ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) -∗ MtWp onExit Mask.top rb.x30) =
    ((∃ₛ rb', Post rb' ∗ R) -∗ MtWp onExit Mask.top rb.x30) := by
    congr 1; congr 1; funext rb'; simp only [Post, sepConj_assoc]
  rw [hK]
  exact Entails.trans (Entails.of_eq (by simp only [sepConj_assoc]))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (lift_ret_cont (Post := Post) (R := R))))) (reaches_to_mtWp_frame R hReach))

theorem mtWp_fupd_intro {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {P : SepProp} (h : P ⊢ |={E,E}=> MtWp onExit E pc) : P ⊢ MtWp onExit E pc :=
  Entails.trans h MtWp.fupd_left

theorem mtWp_step_bind {onExit : ProcessOutcome → Prop} {E : Mask} {pc : BitVec 64}
    {P : SepProp} {Post : Option (BitVec 64) → SepProp}
    (hstep : P ⊢ WpOneStep onExit E pc Post)
    (hcont : ∀ opc, Post opc ⊢ match opc with | some pc' => MtWp onExit E pc' | none => emp) :
    P ⊢ MtWp onExit E pc :=
  Entails.trans hstep (Entails.trans (WpOneStep.mono hcont) WpOneStep.to_mtWp)

theorem mtWp_inv_open_timeless {onExit : ProcessOutcome → Prop} {N E : Mask} {pc : BitVec 64}
    {I R : SepProp} [Objective I] [SepTimeless I] {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E)
    (hstep : (I ∗ R) ⊢ WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc))
    (hcont : ∀ opc, Post opc ⊢ match opc with | some pc' => MtWp onExit E pc' | none => emp) :
    (inv N I ∗ R) ⊢ MtWp onExit E pc :=
  mtWp_step_bind (Entails.trans (sepConj_mono_right _
    (sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm R I)) hstep)))
    (WpOneStep.inv_open_timeless hsub)) hcont

theorem mtWp_inv_open {onExit : ProcessOutcome → Prop} {N E : Mask} {pc : BitVec 64}
    {I R : SepProp} [Objective I] {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E)
    (hstep : ((▷ I) ∗ R) ⊢ WpOneStep onExit (Mask.diff E N) pc (fun opc => (▷ I) ∗ Post opc))
    (hcont : ∀ opc, Post opc ⊢ match opc with | some pc' => MtWp onExit E pc' | none => emp) :
    (inv N I ∗ R) ⊢ MtWp onExit E pc :=
  mtWp_step_bind (Entails.trans (sepConj_mono_right _
    (sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm R (▷ I))) hstep)))
    (WpOneStep.inv_open hsub)) hcont

/-- Open an arbitrary (possibly non-timeless) invariant `inv N I` around an atomic `WpOneStep`
    by spending one later credit `lc 1`, stripping `▷` before the step. -/
theorem mtWp_inv_open_lc {onExit : ProcessOutcome → Prop} {N E : Mask} {pc : BitVec 64}
    {I R : SepProp} [Objective I] {Post : Option (BitVec 64) → SepProp}
    (hsub : Mask.sub N E)
    (hstep : (I ∗ R) ⊢ WpOneStep onExit (Mask.diff E N) pc (fun opc => I ∗ Post opc))
    (hcont : ∀ opc, Post opc ⊢ match opc with | some pc' => MtWp onExit E pc' | none => emp) :
    (inv N I ∗ lc 1 ∗ R) ⊢ MtWp onExit E pc :=
  mtWp_step_bind (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm R I)) hstep))))
    (WpOneStep.inv_open_lc hsub)) hcont

end SepCombinators

end
end AtomSep.Unified
