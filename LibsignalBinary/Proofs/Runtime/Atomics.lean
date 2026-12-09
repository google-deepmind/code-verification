/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec

/-!
# Out-of-Line `compiler_builtins` Atomics (`LibsignalBinary.Proofs.Runtime.Atomics`)

Verifies the 3 `compiler_builtins` out-of-line atomic code atoms in `GeneratedLean.RuntimeAtoms`
across both the `have_lse_atomics = 0#8` LL/SC loop (`Reaches.intro_exclFuel`) and the LSE fast path
([LibsignalBinary](../../../README.md)):
1. `aarch64_cas8_acq_relAtom` (`__aarch64_cas8_acq_rel`),
2. `aarch64_ldadd8_relAtom` (`__aarch64_ldadd8_rel`),
3. `aarch64_ldadd8_relaxAtom` (`__aarch64_ldadd8_relax`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Atomics

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow regsOwn ptsTo ptsToU8 ptsToU64 exclFuel subPState
  sepConj_mono_right sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (OutlineAtomicPreserved aarch64Cas8AcqSpec)
open LibsignalBinary.Generated.Runtime (
  aarch64_cas8_acq_relAtom aarch64_ldadd8_relAtom aarch64_ldadd8_relaxAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  OutlineLdaddPreserved aarch64Cas8AcqRelSpec aarch64Ldadd8Spec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

/-! ## 1. `__aarch64_cas8_acq_rel` -/

private theorem cas8_acq_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 expected : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2.toNat % 8 = 0 →
      rb.x16 = expected →
      Reaches onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full
                (leBytes64 (if old0 == expected then rb.x1 else old0)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      rw [heq]
      simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_branch hne
    · have hneq : (old0 == expected) = false := by
        simpa [hx16] using hne
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        simpa [hx16] using hne
      sym_stxr _hk
      · rw [heq]
        simp only [↓reduceIte]
        sym_steps
        sym_ret
        exact OutlineAtomicPreserved.of_fields
      · sym_step
        rw [Nat.add_sub_cancel]
        norm_regs
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
              regsOwn { rb with x0 := old0,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState old0 rb.x16 } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full (leBytes64 old0) ∗
              exclFuel k)
            (by sep_perm) (ih _ halign hx16))
        exact sepConj_mono_right _ (sepExists_mono fun rb' =>
          pure_sepConj_elim_left fun hcs' =>
            pure_sepConj_intro_left
              (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
              (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                  pure_sepConj_intro_left
                    ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                    (Entails.refl _)))))

/-- `aarch64_cas8_acq_relAtom` satisfies `aarch64Cas8AcqRelSpec`. -/
theorem aarch64_cas8_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Cas8AcqRelSpec, aarch64Cas8AcqSpec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x2.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x2 .full (leBytes64 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch _hlse
  · sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (cas8_acq_rel_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · sym_steps 1
    have hcas_eq :
        (if old0 == rb.x0 then leBytes64 rb.x1 else leBytes64 old0) =
        leBytes64 (if old0 == rb.x0 then rb.x1 else old0) := by
      cases (old0 == rb.x0) <;> rfl
    rw [hcas_eq]
    sym_ret
    exact OutlineAtomicPreserved.of_fields

theorem aarch64_cas8_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_cas8_acq_rel" = pl.atomAddr aarch64_cas8_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel")
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas8_acq_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## 2. `__aarch64_ldadd8_rel` -/

private theorem ldadd8_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 addend : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 8 = 0 →
      rb.x16 = addend →
      Reaches onExit (pl.atomAddr aarch64_ldadd8_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes64 (old0 + addend)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      refine Reaches.mono_post (fun _ => ?_)
        (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
            regsOwn { rb with x0 := old0,
                              x15 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                              x17 := old0 + rb.x16 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes64 old0) ∗
            exclFuel k)
          (by sep_perm) (ih _ halign hx16))
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs' =>
          pure_sepConj_intro_left
            (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                pure_sepConj_intro_left
                  ⟨hx0, OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa⟩
                  (Entails.refl _)))))

/-- `aarch64_ldadd8_relAtom` satisfies `aarch64Ldadd8Spec`. -/
theorem aarch64_ldadd8_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd8_relAtom.id)
      (CodeAtomLoaded aarch64_ldadd8_relAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Ldadd8Spec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes64 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch _hlse
  · sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (ldadd8_rel_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · sym_steps 1
    sym_ret
    exact OutlineLdaddPreserved.of_fields

theorem aarch64_ldadd8_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_ldadd8_rel" = pl.atomAddr aarch64_ldadd8_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_rel")
      (CodeAtomLoaded aarch64_ldadd8_relAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd8_rel_atom_ok onExit pl dqLse lseFlag old0

/-! ## 3. `__aarch64_ldadd8_relax` -/

private theorem ldadd8_relax_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 addend : BitVec 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 8 = 0 →
      rb.x16 = addend →
      Reaches onExit (pl.atomAddr aarch64_ldadd8_relaxAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes64 (old0 + addend)))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr _hk
    · rw [hx16]
      sym_steps
      sym_ret
      exact OutlineLdaddPreserved.of_fields
    · sym_step
      rw [Nat.add_sub_cancel]
      norm_regs
      refine Reaches.mono_post (fun _ => ?_)
        (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
            regsOwn { rb with x0 := old0,
                              x15 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                              x17 := old0 + rb.x16 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes64 old0) ∗
            exclFuel k)
          (by sep_perm) (ih _ halign hx16))
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs' =>
          pure_sepConj_intro_left
            (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                pure_sepConj_intro_left
                  ⟨hx0, OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa⟩
                  (Entails.refl _)))))

/-- `aarch64_ldadd8_relaxAtom` satisfies `aarch64Ldadd8Spec`. -/
theorem aarch64_ldadd8_relax_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd8_relaxAtom.id)
      (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aarch64Ldadd8Spec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1.toNat % 8 = 0⌝ ∗
    (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes64 old0)))
  · sep_perm
  apply Reaches.pure_left
  intro halign
  sym_steps 2
  sym_branch _hlse
  · sym_steps 1
    norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre
        (P' := CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
          regsOwn { rb with x16 := rb.x0 } ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes64 old0) ∗
          exclFuel k)
        (by sep_perm)
        (ldadd8_relax_llsc_loop onExit pl dqLse lseFlag old0 rb.x0 k
          { rb with x16 := rb.x0 } halign rfl))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left
          (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa⟩
                (Entails.refl _)))))
  · sym_steps 1
    sym_ret
    exact OutlineLdaddPreserved.of_fields

theorem aarch64_ldadd8_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_ldadd8_relax" = pl.atomAddr aarch64_ldadd8_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_relax")
      (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd8_relax_atom_ok onExit pl dqLse lseFlag old0

/-! ## 4. `RuntimeLoadedCtx` Turnkey Corollaries -/

theorem cas8_acq_rel_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel") ctx
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (aarch64_cas8_acq_rel_sym_ok dqLse lseFlag old0 hpl.sym_cas8_acq_rel)

theorem ldadd8_rel_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_rel") ctx
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (aarch64_ldadd8_rel_sym_ok dqLse lseFlag old0 hpl.sym_ldadd8_rel)

theorem ldadd8_relax_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_relax") ctx
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (aarch64_ldadd8_relax_sym_ok dqLse lseFlag old0 hpl.sym_ldadd8_relax)

end LibsignalBinary.Proofs.Runtime.Atomics
