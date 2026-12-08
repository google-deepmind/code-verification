/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
-- proof-setup: allow-public-import (preserve transitive public import for downstream modules)
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc

/-!
# Linear-Overhead Relocated Description-Bit Weights (`CompRelocWeight`)

Untrusted, proofs only (`0` `ReductionDsl` imports).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight

open _root_.MainSecurity (OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  natFieldBits)

/-! ## §1. Wide-Field Bits & Special-Instruction Counts -/

@[expose] def fmaxInstr {r : ℕ} : RAMInstr r → ℕ
  | .const d v => max d.val v
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => max d.val s.val
  | .bin _ d i j => max d.val (max i.val j.val)
  | .jump t => t
  | .branch (.eq i j) t | .branch (.lt i j) t => max i.val (max j.val t)
  | .query p l o n => max p.val (max l.val (max o.val n.val))
  | .macro m p l o n => max m (max p.val (max l.val (max o.val n.val)))

@[expose] def wideBitsAt {r : ℕ} (N : ℕ) (i : RAMInstr r) : ℕ :=
  if fmaxInstr i ≤ N then 0 else natFieldBits (fmaxInstr i)

@[expose] def wideSumAt {r : ℕ} (N : ℕ) (p : RAMProgram r) : ℕ :=
  (p.map (wideBitsAt N)).sum

@[simp] theorem wideSumAt_nil {r : ℕ} (N : ℕ) : wideSumAt (r := r) N [] = 0 := rfl

@[simp] theorem wideSumAt_cons {r : ℕ} (N : ℕ) (i : RAMInstr r) (p : RAMProgram r) :
    wideSumAt N (i :: p) = wideBitsAt N i + wideSumAt N p := rfl

@[simp] theorem wideSumAt_append {r : ℕ} (N : ℕ) (p q : RAMProgram r) :
    wideSumAt N (p ++ q) = wideSumAt N p + wideSumAt N q := by
  simp [wideSumAt, List.map_append, List.sum_append]

@[expose] def isQueryInstr {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ => true
  | _ => false

@[expose] def isHaltInstr {r : ℕ} : RAMInstr r → Bool
  | .halt _ _ => true
  | _ => false

@[expose] def isMacroInstr {r : ℕ} : RAMInstr r → Bool
  | .macro _ _ _ _ _ => true
  | _ => false

@[expose] def isPlainInstr {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .halt _ _ | .macro _ _ _ _ _ => false
  | _ => true

@[expose] def progQueryCount {r : ℕ} (p : RAMProgram r) : ℕ := p.countP isQueryInstr
@[expose] def progHaltCount {r : ℕ} (p : RAMProgram r) : ℕ := p.countP isHaltInstr
@[expose] def progMacroCount {r : ℕ} (p : RAMProgram r) : ℕ := p.countP isMacroInstr
@[expose] def PlainProg {r : ℕ} (p : RAMProgram r) : Prop := p.all isPlainInstr = true

@[simp] theorem progQueryCount_nil {r : ℕ} : progQueryCount (r := r) [] = 0 := rfl
@[simp] theorem progHaltCount_nil {r : ℕ} : progHaltCount (r := r) [] = 0 := rfl
@[simp] theorem progMacroCount_nil {r : ℕ} : progMacroCount (r := r) [] = 0 := rfl

@[simp] theorem progQueryCount_append {r : ℕ} (p q : RAMProgram r) :
    progQueryCount (p ++ q) = progQueryCount p + progQueryCount q := List.countP_append ..

@[simp] theorem progHaltCount_append {r : ℕ} (p q : RAMProgram r) :
    progHaltCount (p ++ q) = progHaltCount p + progHaltCount q := List.countP_append ..

@[simp] theorem progMacroCount_append {r : ℕ} (p q : RAMProgram r) :
    progMacroCount (p ++ q) = progMacroCount p + progMacroCount q := List.countP_append ..

theorem progQueryCount_le_length {r : ℕ} (p : RAMProgram r) : progQueryCount p ≤ p.length :=
  List.countP_le_length

theorem progHaltCount_le_length {r : ℕ} (p : RAMProgram r) : progHaltCount p ≤ p.length :=
  List.countP_le_length

theorem progMacroCount_le_length {r : ℕ} (p : RAMProgram r) : progMacroCount p ≤ p.length :=
  List.countP_le_length

@[simp] theorem plainProg_nil {r : ℕ} : PlainProg (r := r) [] := rfl

theorem plainProg_cons {r : ℕ} {i : RAMInstr r} {p : RAMProgram r} :
    PlainProg (i :: p) ↔ isPlainInstr i = true ∧ PlainProg p := by simp [PlainProg]

theorem plainProg_append {r : ℕ} {p q : RAMProgram r} :
    PlainProg (p ++ q) ↔ PlainProg p ∧ PlainProg q := by simp [PlainProg]

theorem plainProg_counts_zero {r : ℕ} {p : RAMProgram r} (hp : PlainProg p) :
    progQueryCount p = 0 ∧ progHaltCount p = 0 ∧ progMacroCount p = 0 := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i tl ih =>
    rw [plainProg_cons] at hp; obtain ⟨hq, hh, hm⟩ := ih hp.2
    cases i <;>
      simp only [isPlainInstr, isQueryInstr, isHaltInstr, isMacroInstr, progQueryCount,
        progHaltCount, progMacroCount, List.countP_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at hp ⊢ <;>
      first | exact ⟨hq, hh, hm⟩ | exact absurd hp.1 (by decide)

/-! ## §2. Linear Relocated Weights & Contracts (`#66 kindRed` & `#67 prefixRedG`) -/

@[expose] def kindPhaseRelocWeight25 {r : ℕ} (p : RAMProgram r) : ℕ :=
  97 * p.length + wideSumAt (2 ^ 25) p +
    2500 * progQueryCount p + 300 * progHaltCount p + 140 * progMacroCount p

@[expose] def kindTransducerRelocWeight25 (R : OracleRAMTransducer) : ℕ :=
  kindPhaseRelocWeight25 R.initP + kindPhaseRelocWeight25 R.handleP +
    kindPhaseRelocWeight25 R.finishP

@[expose] def kindPhaseLenSum (R : OracleRAMTransducer) : ℕ :=
  R.initP.length + R.handleP.length + R.finishP.length

@[expose] def KindRelocLinearOK (R : OracleRAMTransducer) (D_comp : ℕ) : Prop :=
  R.r ≤ 256 ∧ R.descBits ≤ 2 ^ 50 ∧ kindPhaseLenSum R ≤ 700000 ∧
    kindTransducerRelocWeight25 R + 2 ^ 18 ≤ D_comp

theorem KindRelocLinearOK.mono {R : OracleRAMTransducer} {D₁ D₂ : ℕ}
    (h : KindRelocLinearOK R D₁) (hLe : D₁ ≤ D₂) : KindRelocLinearOK R D₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hLe⟩

@[expose] def prefPhaseRelocWeight25 {r : ℕ} (p : RAMProgram r) : ℕ :=
  93 * p.length + wideSumAt (2 ^ 25) p +
    1500 * progQueryCount p + 300 * progHaltCount p + 140 * progMacroCount p

@[expose] def prefTransducerRelocWeight25 (R : TwoStageRAMTransducer) : ℕ :=
  prefPhaseRelocWeight25 R.initP + prefPhaseRelocWeight25 R.handlePreP +
    prefPhaseRelocWeight25 R.chDoneP + prefPhaseRelocWeight25 R.resumeP +
    prefPhaseRelocWeight25 R.handlePostP + prefPhaseRelocWeight25 R.finishP

@[expose] def prefPhaseLenSum (R : TwoStageRAMTransducer) : ℕ :=
  R.initP.length + R.handlePreP.length + R.chDoneP.length +
    R.resumeP.length + R.handlePostP.length + R.finishP.length

@[expose] def prefPhaseQuerySum (R : TwoStageRAMTransducer) : ℕ :=
  progQueryCount R.initP + progQueryCount R.handlePreP + progQueryCount R.chDoneP +
    progQueryCount R.resumeP + progQueryCount R.handlePostP + progQueryCount R.finishP

@[expose] def prefPhaseHaltSum (R : TwoStageRAMTransducer) : ℕ :=
  progHaltCount R.initP + progHaltCount R.handlePreP + progHaltCount R.chDoneP +
    progHaltCount R.resumeP + progHaltCount R.handlePostP + progHaltCount R.finishP

@[expose] def PrefRelocLinearOK (R : TwoStageRAMTransducer) (D_comp : ℕ) : Prop :=
  R.r ≤ 256 ∧ R.descBits ≤ 2 ^ 50 ∧
    prefPhaseLenSum R ≤ 2500000 ∧ prefPhaseQuerySum R ≤ 2000 ∧ prefPhaseHaltSum R ≤ 2000 ∧
    prefTransducerRelocWeight25 R + 2 ^ 21 ≤ D_comp

theorem PrefRelocLinearOK.mono {R : TwoStageRAMTransducer} {D₁ D₂ : ℕ}
    (h : PrefRelocLinearOK R D₁) (hLe : D₁ ≤ D₂) : PrefRelocLinearOK R D₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.trans hLe⟩

end Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
