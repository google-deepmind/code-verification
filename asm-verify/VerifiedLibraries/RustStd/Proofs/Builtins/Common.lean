/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64

/-!
# Shared Out-of-Line Atomic Helper Conventions (`VerifiedLibraries.RustStd.Proofs.Builtins.Common`)

Defines `OutlineAtomicPreserved`, capturing GCC/LLVM's AArch64 out-of-line atomic helper ABI:
`__aarch64_cas*` and `__aarch64_swp*` only modify `x0` (old value), `x16`, `x17`, and `pstate`,
preserving `x1..x15` and `x18` in addition to `CalleeSavedPreserved`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open AtomSep

/-- GCC/LLVM AArch64 out-of-line atomic helper register preservation:
    preserves `x1..x15` and `x18` (only `x0`, `x16`, `x17`, and `pstate` are clobbered;
    `x19..x29` and `sp` are covered by `CalleeSavedPreserved`). -/
@[expose] def OutlineAtomicPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x18 = rb.x18

theorem OutlineAtomicPreserved.of_fields {rb rb' : MachineRegs}
    (h1 : rb'.x1 = rb.x1 := by rfl) (h2 : rb'.x2 = rb.x2 := by rfl)
    (h3 : rb'.x3 = rb.x3 := by rfl) (h4 : rb'.x4 = rb.x4 := by rfl)
    (h5 : rb'.x5 = rb.x5 := by rfl) (h6 : rb'.x6 = rb.x6 := by rfl)
    (h7 : rb'.x7 = rb.x7 := by rfl) (h8 : rb'.x8 = rb.x8 := by rfl)
    (h9 : rb'.x9 = rb.x9 := by rfl) (h10 : rb'.x10 = rb.x10 := by rfl)
    (h11 : rb'.x11 = rb.x11 := by rfl) (h12 : rb'.x12 = rb.x12 := by rfl)
    (h13 : rb'.x13 = rb.x13 := by rfl) (h14 : rb'.x14 = rb.x14 := by rfl)
    (h15 : rb'.x15 = rb.x15 := by rfl) (h18 : rb'.x18 = rb.x18 := by rfl) :
    OutlineAtomicPreserved rb rb' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h18⟩

theorem OutlineAtomicPreserved.refl (rb : MachineRegs) :
    OutlineAtomicPreserved rb rb :=
  OutlineAtomicPreserved.of_fields

theorem OutlineAtomicPreserved.trans {rb0 rb1 rb2 : MachineRegs}
    (h01 : OutlineAtomicPreserved rb0 rb1) (h12 : OutlineAtomicPreserved rb1 rb2) :
    OutlineAtomicPreserved rb0 rb2 := by
  unfold OutlineAtomicPreserved at h01 h12 ⊢
  exact ⟨h12.1.trans h01.1,
         h12.2.1.trans h01.2.1,
         h12.2.2.1.trans h01.2.2.1,
         h12.2.2.2.1.trans h01.2.2.2.1,
         h12.2.2.2.2.1.trans h01.2.2.2.2.1,
         h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Persistent CPU-feature guard for LLVM outline atomics: when `__aarch64_have_lse_atomics`
    holds a non-zero byte `lseFlag`, the running CPU must support `FEAT_LSE` (`cpuLse`). -/
@[expose] def lseFlagGuard (lseFlag : BitVec 8) : SepProp :=
  if lseFlag == 0#8 then emp else cpuLse

instance sepPersistent_lseFlagGuard (lseFlag : BitVec 8) :
    SepPersistent (lseFlagGuard lseFlag) := by
  unfold lseFlagGuard; split <;> infer_instance

@[simp] theorem lseFlagGuard_zero : lseFlagGuard 0#8 = emp := rfl

theorem lseFlagGuard_eq_cpuLse {lseFlag : BitVec 8}
    (hne : (lseFlag == 0#8) = false) :
    lseFlagGuard lseFlag = cpuLse := by
  simp [lseFlagGuard, hne]

theorem lseFlagGuard_eq_cpuLse_of_ne {lseFlag : BitVec 8}
    (hne : lseFlag ≠ 0#8) :
    lseFlagGuard lseFlag = cpuLse :=
  lseFlagGuard_eq_cpuLse (beq_eq_false_iff_ne.mpr hne)

theorem lseFlagGuard_eq_cpuLse_of_zext64 {lseFlag : BitVec 8}
    (hne : (BitVec.zeroExtend 64 lseFlag == 0#64) = false) :
    lseFlagGuard lseFlag = cpuLse := by
  apply lseFlagGuard_eq_cpuLse
  cases h : (lseFlag == 0#8)
  · rfl
  · exfalso
    have h0 : lseFlag = 0#8 := beq_iff_eq.mp h
    subst h0
    simp at hne

theorem lseFlagGuard_eq_cpuLse_of_zext32 {lseFlag : BitVec 8}
    (hne : (BitVec.zeroExtend 32 lseFlag == 0#32) = false) :
    lseFlagGuard lseFlag = cpuLse := by
  apply lseFlagGuard_eq_cpuLse
  cases h : (lseFlag == 0#8)
  · rfl
  · exfalso
    have h0 : lseFlag = 0#8 := beq_iff_eq.mp h
    subst h0
    simp at hne

theorem lseFlagGuard_of_cpuLse (lseFlag : BitVec 8) :
    cpuLse ⊢ lseFlagGuard lseFlag := by
  unfold lseFlagGuard
  split
  · exact affine_elim _
  · exact Entails.rfl

theorem ctx_with_lseFlagGuard {ctx P : SepProp} {lseFlag : BitVec 8}
    (hP : ctx ⊢ P) (hlse : ctx ⊢ lseFlagGuard lseFlag) :
    ctx ⊢ P ∗ lseFlagGuard lseFlag :=
  Entails.trans (extract_pers hlse)
    (Entails.trans (sepConj_mono_right _ hP) (Entails.of_eq (sepConj_comm _ _)))

end VerifiedLibraries.RustStd
end
