/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalAes
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundVm
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundSyscall
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundInstMem

/-!
# Soundness of All Non-Memory Instructions and Top-Level `fastEvalInstPartial`

Spec-free soundness proofs for every non-memory instruction arm of `fastEvalInstPartial` (control
flow, scalar ALU, conditional select/compare, bitfield, system registers, halt, FP/SIMD/Crypto),
combined with `PartialEvalSoundInstMem` and `PartialEvalSoundSyscall` into the top-level
`fastEvalInstPartial_pure_sound`, `fastEvalInstPartial_guardedStatic`, and
`fastEvalInstPartial_step_sound` theorems against `Arm64.Step`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundInst

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
open Symbolic.BugInjection.Proofs.CliExec.FastEval
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundVm
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundSyscall
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundInstMem

/-! ## 1. Pure Non-Memory Helpers & Ghost-State Transfer Lemmas -/

private theorem keepsFrozen_refl (m : Memory) : m.KeepsFrozen m := fun _ _ => ⟨rfl, rfl, rfl⟩

private theorem agrees_writeReg64_advancePC_tag {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (r : Reg) {shVal realVal : BitVec 64} {tag : RegTag}
    (htag : RegTag.Agrees ρ ps.mmaps.length shVal realVal tag)
    (hsp : r = .sp → realVal = shVal) :
    ({ ps with fs := (ps.fs.writeReg64 r shVal).advancePC }.setGprTag r tag).Agrees ρ
      ((s.writeReg64 r realVal).advancePC) := by
  have h1 := agrees_advancePC (agrees_writeReg64_tag h r htag hsp)
  cases r with
  | sp | xzr => exact h1
  | gpr idx =>
    unfold PartialFastState.setGprTag at h1 ⊢
    by_cases h31 : (idx == 31#5) = true
    · simpa [h31] using h1
    · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases tag <;> simpa [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq] using h1

private theorem agrees_writeReg64_advancePC_conc {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (r : Reg) (val : BitVec 64) :
    ({ ps with fs := (ps.fs.writeReg64 r val).advancePC }.setGprTag r .conc).Agrees ρ
      ((s.writeReg64 r val).advancePC) :=
  agrees_writeReg64_advancePC_tag h r rfl (fun _ => rfl)

private theorem agrees_writeReg32_advancePC_tag {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (r : Reg) {shVal realVal : BitVec 32} {tag : RegTag}
    (htag : RegTag.Agrees ρ ps.mmaps.length (shVal.zeroExtend 64) (realVal.zeroExtend 64) tag)
    (hsp : r = .sp → realVal = shVal) :
    ({ ps with fs := (ps.fs.writeReg32 r shVal).advancePC }.setGprTag r tag).Agrees ρ
      ((s.writeReg32 r realVal).advancePC) :=
  agrees_writeReg64_advancePC_tag h r htag (fun hr => congrArg (BitVec.zeroExtend 64) (hsp hr))

private theorem agrees_writeReg_advancePC_tag {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (w : Width) (r : Reg) {shVal realVal : BitVec 64} {tag : RegTag}
    (htag : RegTag.Agrees ρ ps.mmaps.length
      (match w with | .W32 => (shVal.truncate 32).zeroExtend 64 | .W64 => shVal)
      (match w with | .W32 => (realVal.truncate 32).zeroExtend 64 | .W64 => realVal) tag)
    (hsp : r = .sp →
      (match w with | .W32 => (realVal.truncate 32).zeroExtend 64 | .W64 => realVal) =
      (match w with | .W32 => (shVal.truncate 32).zeroExtend 64 | .W64 => shVal)) :
    ({ ps with fs := (ps.fs.writeReg w r shVal).advancePC }.setGprTag r tag).Agrees ρ
      ((s.writeReg w r realVal).advancePC) := by
  cases w with
  | W32 => exact agrees_writeReg64_advancePC_tag h r htag hsp
  | W64 => exact agrees_writeReg64_advancePC_tag h r htag hsp

private theorem agrees_writeReg_advancePC_conc {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (w : Width) (r : Reg) (val : BitVec 64) :
    ({ ps with fs := (ps.fs.writeReg w r val).advancePC }.setGprTag r .conc).Agrees ρ
      ((s.writeReg w r val).advancePC) := by
  cases w with
  | W32 => exact agrees_writeReg64_advancePC_tag h r rfl (fun _ => rfl)
  | W64 => exact agrees_writeReg64_advancePC_tag h r rfl (fun _ => rfl)

private theorem agrees_writeVReg128_advancePC_tag {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (idx : BitVec 5) {shVal realVal : BitVec 128} {tag : VRegTag}
    (htag : VRegTag.Agrees ρ ps.mmaps.length shVal realVal tag) :
    ({ ps with fs := (ps.fs.writeVReg128 idx shVal).advancePC }.setVRegTag idx tag).Agrees ρ
      ((s.writeVReg128 idx realVal).advancePC) := by
  have h1 := agrees_advancePC (agrees_writeVReg128_tag h idx htag)
  unfold PartialFastState.setVRegTag at h1 ⊢
  cases tag <;> simpa [withForcedBinTree_eq] using h1

private theorem agrees_writeVReg128_advancePC_conc {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (idx : BitVec 5) (val : BitVec 128) :
    ({ ps with fs := (ps.fs.writeVReg128 idx val).advancePC }.setVRegTag idx .conc).Agrees ρ
      ((s.writeVReg128 idx val).advancePC) :=
  agrees_writeVReg128_advancePC_tag h idx rfl

private theorem agrees_writeVReg32_advancePC_tag {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (idx : BitVec 5) {shVal realVal : BitVec 32} {tag : VRegTag}
    (htag : VRegTag.Agrees ρ ps.mmaps.length (shVal.zeroExtend 128) (realVal.zeroExtend 128) tag) :
    ({ ps with fs := (ps.fs.writeVReg32 idx shVal).advancePC }.setVRegTag idx tag).Agrees ρ
      ((s.writeVReg32 idx realVal).advancePC) :=
  agrees_writeVReg128_advancePC_tag h idx htag

private theorem agrees_writeVReg64_advancePC_tag {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (idx : BitVec 5) {shVal realVal : BitVec 64} {tag : VRegTag}
    (htag : VRegTag.Agrees ρ ps.mmaps.length (shVal.zeroExtend 128) (realVal.zeroExtend 128) tag) :
    ({ ps with fs := (ps.fs.writeVReg64 idx shVal).advancePC }.setVRegTag idx tag).Agrees ρ
      ((s.writeVReg64 idx realVal).advancePC) :=
  agrees_writeVReg128_advancePC_tag h idx htag

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.div_eq_of_lt hlt]

private theorem list_any_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem reg_eq_of_beq {r1 r2 : Reg} (h : (r1 == r2) = true) : r1 = r2 := by
  cases r1 <;> cases r2
  · exact congrArg Reg.gpr (eq_of_beq (show (_ == _) = true from h))
  · nomatch h
  · nomatch h
  · nomatch h
  · rfl
  · nomatch h
  · nomatch h
  · nomatch h
  · rfl

private theorem agrees_writeReg64_setPC_conc {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (h : ps.Agrees ρ s) (r : Reg) (val target : BitVec 64) :
    ({ ps with fs := (ps.fs.writeReg64 r val).setPC target }.setGprTag r .conc).Agrees ρ
      ((s.writeReg64 r val).setPC target) := by
  have h1 := agrees_setPC (agrees_writeReg64_conc h r val) target
  cases r with
  | sp | xzr => exact h1
  | gpr idx =>
    unfold PartialFastState.setGprTag at h1 ⊢
    by_cases h31 : (idx == 31#5) = true
    · simpa [h31] using h1
    · simpa [Bool.eq_false_iff.mpr h31, withForcedBinTree_eq] using h1

private theorem guardedStaticMapped_withFs' {ps : PartialFastState} {fs' : FastState}
    {pflag fflag : Bool}
    (hgm : GuardedStaticMapped ps) (hmem : fs'.mem = ps.fs.mem) :
    GuardedStaticMapped { ps with fs := fs', pstatePoison := pflag, fpsrPoison := fflag } := by
  intro p hp
  obtain ⟨h1, h2⟩ := hgm p hp
  exact ⟨h1, fun a ha => by dsimp only; rw [hmem]; exact h2 a ha⟩

private theorem guardedStaticMapped_setGprTag' {ps : PartialFastState} (r : Reg) (t : RegTag)
    (hgm : GuardedStaticMapped ps) :
    GuardedStaticMapped (ps.setGprTag r t) := by
  obtain ⟨g', hEq⟩ := setGprTag_eq_update ps r t
  rw [hEq]; exact hgm

private theorem guardedStaticMapped_setVRegTag' {ps : PartialFastState} (idx : BitVec 5)
    (t : VRegTag) (hgm : GuardedStaticMapped ps) :
    GuardedStaticMapped (ps.setVRegTag idx t) := by
  obtain ⟨v', hEq⟩ := setVRegTag_eq_update ps idx t
  rw [hEq]; exact hgm

private theorem setGprTag_guardedStatic (ps : PartialFastState) (r : Reg) (t : RegTag) :
    (ps.setGprTag r t).guardedStatic = ps.guardedStatic := by
  obtain ⟨g', hEq⟩ := setGprTag_eq_update ps r t
  rw [hEq]

private theorem setVRegTag_guardedStatic (ps : PartialFastState) (idx : BitVec 5) (t : VRegTag) :
    (ps.setVRegTag idx t).guardedStatic = ps.guardedStatic := by
  obtain ⟨v', hEq⟩ := setVRegTag_eq_update ps idx t
  rw [hEq]

private theorem setGprTagChecked_elim {ps ps' : PartialFastState} {r : Reg} {t : RegTag}
    (h : setGprTagChecked ps r t = some ps') :
    ps' = ps.setGprTag r t ∧ (r = .sp → t = .conc) := by
  unfold setGprTagChecked at h
  by_cases hbad : (r == .sp && t != .conc) = true
  · simp only [hbad, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    refine ⟨h.symm, fun hr => ?_⟩
    subst hr
    have hsp : (Reg.sp == Reg.sp) = true := rfl
    have hbf := Bool.eq_false_iff.mpr hbad
    simp only [hsp, Bool.true_and, bne_eq_false_iff_eq] at hbf
    exact hbf

private theorem applyOptPState_mem (fs : FastState) (opt : Option PState) :
    (applyOptPState fs opt).mem = fs.mem := by
  cases opt with
  | none => rfl
  | some p => rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl

private theorem setPC_mem (fs : FastState) (pc : BitVec 64) : (fs.setPC pc).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [FastState.setPC]; split <;> rfl

private theorem advancePC_mem (fs : FastState) : fs.advancePC.mem = fs.mem :=
  setPC_mem fs (fs.pc + 4#64)

private theorem writeReg64_mem (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  cases r with
  | gpr _ => simp only [FastState.writeReg64]; split <;> rfl
  | sp => simp only [FastState.writeReg64]; split <;> rfl
  | xzr => rfl

private theorem writeReg_mem (fs : FastState) (w : Width) (r : Reg) (v : BitVec 64) :
    (fs.writeReg w r v).mem = fs.mem := writeReg64_mem fs r _

private theorem writeReg32_mem (fs : FastState) (r : Reg) (v : BitVec 32) :
    (fs.writeReg32 r v).mem = fs.mem := writeReg64_mem fs r _

private theorem writeVReg128_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 128) :
    (fs.writeVReg128 idx v).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl

private theorem writeVReg32_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 32) :
    (fs.writeVReg32 idx v).mem = fs.mem := writeVReg128_mem fs idx _

private theorem writeVReg64_mem (fs : FastState) (idx : BitVec 5) (v : BitVec 64) :
    (fs.writeVReg64 idx v).mem = fs.mem := writeVReg128_mem fs idx _

private theorem setPState_mem (fs : FastState) (p : PState) : (fs.setPState p).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl

private theorem setFpsr_mem (fs : FastState) (v : BitVec 32) : (fs.setFpsr v).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [FastState.setFpsr, withForcedBV_eq, FastState.withFields_eq]

private theorem orFpsr_mem (fs : FastState) (v : BitVec 32) : (fs.orFpsr v).mem = fs.mem :=
  setFpsr_mem fs _

private theorem setTpidrEl0_mem (fs : FastState) (v : BitVec 64) :
    (setTpidrEl0 fs v).mem = fs.mem := by
  unfold setTpidrEl0; simp only [withForcedBV_eq, FastState.withFields_eq]

private theorem setStatus_mem (fs : FastState) (st : ExecStatus) :
    (fs.setStatus st).mem = fs.mem := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [FastState.setStatus, withForcedExecStatus_eq, FastState.withFields_eq]

private theorem cpuState_writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r with
  | sp | xzr => rfl
  | gpr idx =>
    unfold CpuState.writeReg64; split <;> rfl

private theorem cpuState_writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := cpuState_writeReg64_mem s r _

private theorem cpuState_writeReg32_mem (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := cpuState_writeReg64_mem s r _

private theorem regFromZRBits_ne_sp (idx : BitVec 5) : Reg.fromZRBits idx ≠ .sp := by
  unfold Reg.fromZRBits; split <;> intro h <;> cases h

private theorem agrees_applyOptPState_exact {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) {sf : Bool} {optSh optRe : Option PState}
    (hopt : (sf = true → ∃ p, optSh = some p ∧ optRe = some p) ∧
            (sf = false → optSh = none ∧ optRe = none)) :
    ({ ps with fs := applyOptPState ps.fs optSh,
               pstatePoison := if sf then false else ps.pstatePoison }).Agrees ρ
      (match (motive := Option PState → State) optRe with | some p => s.setPState p | none => s) := by
  cases sf with
  | false =>
    obtain ⟨h1, h2⟩ := hopt.2 rfl
    subst h1; subst h2
    simpa [applyOptPState] using hag
  | true =>
    obtain ⟨p, h1, h2⟩ := hopt.1 rfl
    subst h1; subst h2
    exact agrees_setPState hag p

/-- Universal ghost-state transfer for instructions modifying ONLY `vregs rd`, `pc`, `fpsr`, and
possibly `status` (leaving `regs`, `vregs` off `rd`, `sp`, `pstate`, `mem`, `tpidrEl0`, `os`,
`exclFails` unchanged). -/
private theorem partial_of_ghost_vreg_only
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s s' sg' : State} {fs' : FastState}
    {rd : BitVec 5} {tag : VRegTag}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hfs' : fs'.Agrees sg')
    (hregs : ∀ i, sg'.regs.regs i = ps.fs.regs.readGpr i ∧ s'.regs.regs i = s.regs.regs i)
    (hvregs_ne : ∀ i, i ≠ rd → sg'.vregs.regs i = ps.fs.regs.readVReg i ∧ s'.vregs.regs i = s.vregs.regs i)
    (hvreg_rd : VRegTag.Agrees ρ ps.mmaps.length (sg'.vregs.regs rd) (s'.vregs.regs rd) tag)
    (hsp : sg'.sp = ps.fs.sp ∧ s'.sp = s.sp)
    (hpc : sg'.pc = s'.pc)
    (hpstate : sg'.pstate = ps.fs.pstate ∧ s'.pstate = s.pstate)
    (hmem : sg'.mem = fastMemToMemory ps.fs.mem ∧ s'.mem = s.mem)
    (htpidr : sg'.tpidrEl0 = ps.fs.tpidrEl0 ∧ s'.tpidrEl0 = s.tpidrEl0)
    (hfpsr : ps.fpsrPoison = false → sg'.fpsr = s'.fpsr)
    (hos : sg'.os = (fastStateToState ps.fs).os ∧ s'.os = s.os)
    (hexcl : sg'.exclFails = ps.fs.exclFails ∧ s'.exclFails = s.exclFails)
    (hst : sg'.status = s'.status) :
    ({ ps with fs := fs' }.setVRegTag rd tag).Agrees ρ s' ∧
    s.mem.KeepsFrozen s'.mem ∧
    GuardedPreserved ps.guardedStatic s.mem s'.mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd tag) := by
  have hcell : ∀ a : BitVec 64, fs'.mem.cellAt a = ps.fs.mem.cellAt a := fun a => by
    have h1 := hfs'.mem a
    rw [hmem.1] at h1
    exact h1
  have hmem_ag : MemAgrees ρ { ps with fs := fs' } s'.mem := by
    rw [hmem.2]
    exact memAgrees_congr_cellAt (ps' := { ps with fs := fs' }) hag.mem hcell rfl rfl rfl rfl
  have hfs_ag : fs'.fs.Agrees s'.fs := by
    have h1 := hfs'.fs
    have h2 := hag.fs
    have hsg_fs : sg'.fs = fastFsToFsState ps.fs.fs := congrArg (·.fs) hos.1
    have hs_fs : s'.fs = s.fs := congrArg (·.fs) hos.2
    rw [hsg_fs] at h1; rw [hs_fs]
    refine ⟨fun q hq => (h1.1 q hq).trans (h2.1 q hq), h1.2.1.trans h2.2.1,
      fun fd => (h1.2.2 fd).trans (h2.2.2 fd)⟩
  have hag_base : ({ ps with fs := fs' }.setVRegTag rd tag).Agrees ρ s' := by
    obtain ⟨vt', hvt⟩ := setVRegTag_eq_update { ps with fs := fs' } rd tag
    have hget_same : ({ ps with fs := fs' }.setVRegTag rd tag).getVRegTag rd = tag :=
      PartialFastState.getVRegTag_setVRegTag_same _ rd tag
    have hget_ne : ∀ i, i ≠ rd →
        ({ ps with fs := fs' }.setVRegTag rd tag).getVRegTag i = ps.getVRegTag i := fun i hne =>
      PartialFastState.getVRegTag_setVRegTag_ne _ hne.symm tag
    have hget_gpr : ∀ i,
        ({ ps with fs := fs' }.setVRegTag rd tag).getGprTag (.gpr i) = ps.getGprTag (.gpr i) := by
      intro i; rw [hvt]; rfl
    have hmem_ag' : MemAgrees ρ ({ ps with fs := fs' }.setVRegTag rd tag) s'.mem := by
      rw [hvt]
      exact memAgrees_congr_cellAt (ps' := { ps with fs := fs', vregTags := vt' }) hag.mem
        hcell rfl rfl rfl rfl |> (hmem.2 ▸ ·)
    refine
      { gprs := fun idx h31 => by
          rw [hget_gpr idx, hvt]; dsimp only
          have hsh : fs'.readReg64 (.gpr idx) = ps.fs.readReg64 (.gpr idx) := by
            rw [FastState.readReg64_eq hfs']
            simp only [FastState.readReg64, CpuState.readReg64, beq_false_of_ne h31,
              Bool.false_eq_true, ↓reduceIte]
            exact (hregs idx).1
          have hre : s'.readReg64 (.gpr idx) = s.readReg64 (.gpr idx) := by
            simp only [CpuState.readReg64, beq_false_of_ne h31, Bool.false_eq_true, ↓reduceIte]
            exact (hregs idx).2
          rw [hsh, hre]; exact hag.gprs idx h31
        vregs := fun idx => by
          have hsh : ({ ps with fs := fs' }.setVRegTag rd tag).fs.readVReg128 idx = sg'.vregs.regs idx := by
            rw [hvt]; exact FastState.readVReg128_eq hfs' idx
          have hmmaps : ({ ps with fs := fs' }.setVRegTag rd tag).mmaps.length = ps.mmaps.length := by
            rw [hvt]
          by_cases heq : idx = rd
          · subst heq; rw [hget_same, hsh, hmmaps]; exact hvreg_rd
          · rw [hget_ne idx heq, hsh, hmmaps, (hvregs_ne idx heq).1]
            have hre : s'.readVReg128 idx = s.readVReg128 idx := (hvregs_ne idx heq).2
            rw [hre]; exact hag.vregs idx
        sp := by rw [hvt]; exact hfs'.sp.trans (hsp.1.trans (hag.sp.trans hsp.2.symm))
        pc := by rw [hvt]; exact hfs'.pc.trans hpc
        pstate := fun hnp => by
          rw [hvt] at hnp ⊢
          exact hfs'.pstate.trans (hpstate.1.trans ((hag.pstate hnp).trans hpstate.2.symm))
        fpsr := fun hnf => by
          rw [hvt] at hnf ⊢
          exact hfs'.fpsr.trans (hfpsr hnf)
        mem := hmem_ag'
        tpidrEl0 := by rw [hvt]; exact hfs'.tpidrEl0.trans (htpidr.1.trans (hag.tpidrEl0.trans htpidr.2.symm))
        brkStart := by
          rw [hvt]; exact hfs'.brkStart.trans
            ((congrArg (·.brkStart) hos.1).trans (hag.brkStart.trans (congrArg (·.brkStart) hos.2).symm))
        brk := by
          rw [hvt]; exact hfs'.brk.trans
            ((congrArg (·.brk) hos.1).trans (hag.brk.trans (congrArg (·.brk) hos.2).symm))
        physMemAvail := by
          rw [hvt]; exact hfs'.physMemAvail.trans
            ((congrArg (·.physMemAvail) hos.1).trans (hag.physMemAvail.trans (congrArg (·.physMemAvail) hos.2).symm))
        fs := by rw [hvt]; exact hfs_ag
        exclFails := by rw [hvt]; exact hfs'.exclFails.trans (hexcl.1.trans (hag.exclFails.trans hexcl.2.symm))
        trace := by
          rw [hvt]; exact hfs'.trace.trans
            ((congrArg (·.trace) hos.1).trans (hag.trace.trans (congrArg (·.trace) hos.2).symm))
        status := by rw [hvt]; exact hfs'.status.trans hst
        sigAltStack := by
          rw [hvt]; exact hfs'.sigAltStack.trans
            ((congrArg (·.sigAltStack) hos.1).trans (hag.sigAltStack.trans (congrArg (·.sigAltStack) hos.2).symm))
        sigInv := by
          unfold PartialSigStateInv
          have hp : s'.sigPending = s.sigPending := congrArg (·.sigPending) hos.2
          have hm : s'.sigMask = s.sigMask := congrArg (·.sigMask) hos.2
          rw [hp, hm]; exact hag.sigInv }
  refine ⟨hag_base, ?_, ?_, ?_⟩
  · rw [hmem.2]; exact keepsFrozen_refl _
  · rw [hmem.2]; exact guardedPreserved_refl _ _
  · apply guardedStaticMapped_setVRegTag'
    apply guardedStaticMapped_congr_perm _ _ hgm
    · rfl
    · intro a _ hm; simp only [FastMem.perm, hcell] at hm ⊢; exact hm

private theorem partial_of_ghost_writeVReg128_tag
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : BitVec 5} {vSh vRe : BitVec 128} {tag : VRegTag}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hfs' : fs'.Agrees (((fastStateToState ps.fs).writeVReg128 rd vSh).advancePC))
    (hv : VRegTag.Agrees ρ ps.mmaps.length vSh vRe tag) :
    ({ ps with fs := fs' }.setVRegTag rd tag).Agrees ρ ((s.writeVReg128 rd vRe).advancePC) ∧
    s.mem.KeepsFrozen ((s.writeVReg128 rd vRe).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem ((s.writeVReg128 rd vRe).advancePC).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd tag) := by
  apply partial_of_ghost_vreg_only hag hgm hfs'
  · intro i; exact ⟨rfl, rfl⟩
  · intro i hne
    change (if i = rd then vSh else (fastStateToState ps.fs).vregs.regs i) = ps.fs.regs.readVReg i ∧
           (if i = rd then vRe else s.vregs.regs i) = s.vregs.regs i
    simp [hne]; rfl
  · change VRegTag.Agrees ρ ps.mmaps.length (if rd = rd then vSh else _) (if rd = rd then vRe else _) tag
    simp only [↓reduceIte]; exact hv
  · exact ⟨rfl, rfl⟩
  · dsimp only [CpuState.advancePC, CpuState.writeVReg128, fastStateToState]; rw [hag.pc]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro hnf; exact hag.fpsr hnf
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact hag.status

private theorem partial_of_ghost_writeVReg128_conc
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : BitVec 5} {v : BitVec 128}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hfs' : fs'.Agrees (((fastStateToState ps.fs).writeVReg128 rd v).advancePC)) :
    ({ ps with fs := fs' }.setVRegTag rd .conc).Agrees ρ ((s.writeVReg128 rd v).advancePC) ∧
    s.mem.KeepsFrozen ((s.writeVReg128 rd v).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem ((s.writeVReg128 rd v).advancePC).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd .conc) :=
  partial_of_ghost_writeVReg128_tag hag hgm hfs' rfl

private theorem partial_of_ghost_writeVReg64_conc
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : BitVec 5} {v : BitVec 64}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hfs' : fs'.Agrees (((fastStateToState ps.fs).writeVReg64 rd v).advancePC)) :
    ({ ps with fs := fs' }.setVRegTag rd .conc).Agrees ρ ((s.writeVReg64 rd v).advancePC) ∧
    s.mem.KeepsFrozen ((s.writeVReg64 rd v).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem ((s.writeVReg64 rd v).advancePC).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd .conc) :=
  partial_of_ghost_writeVReg128_conc hag hgm hfs'

private theorem partial_of_ghost_writeVReg128_orFpsr_conc
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : BitVec 5} {v : BitVec 128} {fl : BitVec 32}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hfs' : fs'.Agrees ((((fastStateToState ps.fs).writeVReg128 rd v).orFpsr fl).advancePC)) :
    ({ ps with fs := fs' }.setVRegTag rd .conc).Agrees ρ (((s.writeVReg128 rd v).orFpsr fl).advancePC) ∧
    s.mem.KeepsFrozen (((s.writeVReg128 rd v).orFpsr fl).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (((s.writeVReg128 rd v).orFpsr fl).advancePC).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd .conc) := by
  apply partial_of_ghost_vreg_only hag hgm hfs'
  · intro i; exact ⟨rfl, rfl⟩
  · intro i hne
    change (if i = rd then v else (fastStateToState ps.fs).vregs.regs i) = ps.fs.regs.readVReg i ∧
           (if i = rd then v else s.vregs.regs i) = s.vregs.regs i
    simp [hne]; rfl
  · change VRegTag.Agrees ρ ps.mmaps.length (if rd = rd then v else _) (if rd = rd then v else _) .conc
    simp [VRegTag.Agrees]
  · exact ⟨rfl, rfl⟩
  · dsimp only [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128, fastStateToState]
    rw [hag.pc]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro hnf
    dsimp only [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128, fastStateToState]
    rw [hag.fpsr hnf]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact hag.status

private theorem partial_of_ghost_applySimdResult
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : BitVec 5} {r : Except String (BitVec 128)}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hrd : ps.fs.readVReg128 rd = s.readVReg128 rd)
    (hfs' : fs'.Agrees (applySimdResult (fastStateToState ps.fs) rd r)) :
    ({ ps with fs := fs' }.setVRegTag rd .conc).Agrees ρ (applySimdResult s rd r) ∧
    s.mem.KeepsFrozen (applySimdResult s rd r).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (applySimdResult s rd r).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd .conc) := by
  cases r with
  | ok res =>
    exact partial_of_ghost_writeVReg128_conc hag hgm hfs'
  | error msg =>
    apply partial_of_ghost_vreg_only hag hgm hfs'
    · intro i; exact ⟨rfl, rfl⟩
    · intro i _; exact ⟨rfl, rfl⟩
    · dsimp only [applySimdResult, CpuState.setStatus, fastStateToState, VRegTag.Agrees]
      exact hrd.symm
    · exact ⟨rfl, rfl⟩
    · exact hag.pc
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · intro hnf; exact hag.fpsr hnf
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rfl

private theorem partial_of_ghost_applySimdSatResult
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : BitVec 5} {r : Except String (BitVec 128)} {sat : Option (BitVec 32)}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hrd : ps.fs.readVReg128 rd = s.readVReg128 rd)
    (hfs' : fs'.Agrees (applySimdSatResult (fastStateToState ps.fs) rd r sat)) :
    ({ ps with fs := fs' }.setVRegTag rd .conc).Agrees ρ (applySimdSatResult s rd r sat) ∧
    s.mem.KeepsFrozen (applySimdSatResult s rd r sat).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (applySimdSatResult s rd r sat).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setVRegTag rd .conc) := by
  cases r with
  | ok res =>
    cases sat with
    | none => exact partial_of_ghost_writeVReg128_conc hag hgm hfs'
    | some fl => exact partial_of_ghost_writeVReg128_orFpsr_conc hag hgm hfs'
  | error msg =>
    apply partial_of_ghost_vreg_only hag hgm hfs'
    · intro i; exact ⟨rfl, rfl⟩
    · intro i _; exact ⟨rfl, rfl⟩
    · dsimp only [applySimdSatResult, CpuState.setStatus, fastStateToState, VRegTag.Agrees]
      exact hrd.symm
    · exact ⟨rfl, rfl⟩
    · exact hag.pc
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · intro hnf; exact hag.fpsr hnf
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rfl

private theorem partial_of_ghost_writeReg_orFpsr_conc
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {rd : Reg} {v : BitVec 64} {fl : BitVec 32}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hnesp : rd ≠ .sp)
    (hfs' : fs'.Agrees ((((fastStateToState ps.fs).writeReg64 rd v).orFpsr fl).advancePC)) :
    ({ ps with fs := fs' }.setGprTag rd .conc).Agrees ρ (((s.writeReg64 rd v).orFpsr fl).advancePC) ∧
    s.mem.KeepsFrozen (((s.writeReg64 rd v).orFpsr fl).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (((s.writeReg64 rd v).orFpsr fl).advancePC).mem ∧
    GuardedStaticMapped ({ ps with fs := fs' }.setGprTag rd .conc) := by
  have hcell : ∀ a : BitVec 64, fs'.mem.cellAt a = ps.fs.mem.cellAt a := fun a => by
    have h1 := hfs'.mem a
    dsimp only [CpuState.advancePC, CpuState.orFpsr] at h1
    rw [cpuState_writeReg64_mem] at h1
    exact h1
  have hmem_s : (((s.writeReg64 rd v).orFpsr fl).advancePC).mem = s.mem := by
    dsimp only [CpuState.advancePC, CpuState.orFpsr]; exact cpuState_writeReg64_mem s rd v
  have hfs_ag : fs'.fs.Agrees s.fs := by
    have h1 := hfs'.fs
    have h2 := hag.fs
    have hsg_fs : ((((fastStateToState ps.fs).writeReg64 rd v).orFpsr fl).advancePC).fs =
        fastFsToFsState ps.fs.fs := by
      cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr idx => unfold CpuState.writeReg64; split <;> rfl
    rw [hsg_fs] at h1
    exact ⟨fun q hq => (h1.1 q hq).trans (h2.1 q hq), h1.2.1.trans h2.2.1,
      fun fd => (h1.2.2 fd).trans (h2.2.2 fd)⟩
  obtain ⟨gt', hgt⟩ := setGprTag_eq_update { ps with fs := fs' } rd .conc
  have hwr_same : ∀ (st : State) (i : BitVec 5), i ≠ 31#5 →
      ((st.writeReg64 rd v).orFpsr fl).advancePC.readReg64 (.gpr i) =
      if rd = .gpr i then v else st.readReg64 (.gpr i) := by
    intro st i hi
    cases rd with
    | sp => exact absurd rfl hnesp
    | xzr =>
      have hne : ¬ (Reg.xzr = Reg.gpr i) := by intro h; cases h
      simp only [CpuState.advancePC, CpuState.orFpsr, CpuState.writeReg64, hne, ↓reduceIte]; rfl
    | gpr j =>
      by_cases hj : j = 31#5
      · subst hj
        have hne : ¬ (Reg.gpr 31#5 = Reg.gpr i) := fun h => by injection h with h; exact hi h.symm
        simp only [CpuState.advancePC, CpuState.orFpsr, CpuState.writeReg64, beq_self_eq_true,
          ↓reduceIte, hne]; rfl
      · simp only [CpuState.advancePC, CpuState.orFpsr, CpuState.writeReg64,
          beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte, CpuState.readReg64,
          beq_false_of_ne hi, RegFile.write, RegFile.read]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : ¬ (Reg.gpr j = Reg.gpr i) := fun h => by injection h with h; exact hij h.symm
          simp [hij, hne]
  have hag_res : ({ ps with fs := fs' }.setGprTag rd .conc).Agrees ρ (((s.writeReg64 rd v).orFpsr fl).advancePC) := by
    have hmem_ag' : MemAgrees ρ ({ ps with fs := fs' }.setGprTag rd .conc)
        (((s.writeReg64 rd v).orFpsr fl).advancePC).mem := by
      rw [hgt, hmem_s]
      exact memAgrees_congr_cellAt (ps' := { ps with fs := fs', gprTags := gt' }) hag.mem hcell rfl rfl rfl rfl
    have hsp_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).sp = st.sp := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hpc_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).pc = st.pc + 4#64 := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hps_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).pstate = st.pstate := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hfpsr_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).fpsr = st.fpsr ||| fl := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hvr_eq : ∀ (st : State) (i : BitVec 5), (((st.writeReg64 rd v).orFpsr fl).advancePC).vregs.regs i = st.vregs.regs i := by
      intro st i; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have htp_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).tpidrEl0 = st.tpidrEl0 := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hos_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).os = st.os := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hex_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).exclFails = st.exclFails := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    have hst_eq : ∀ st : State, (((st.writeReg64 rd v).orFpsr fl).advancePC).status = st.status := by
      intro st; cases rd with
      | sp => exact absurd rfl hnesp
      | xzr => rfl
      | gpr j => unfold CpuState.writeReg64; split <;> rfl
    refine
      { gprs := fun idx h31 => by
          have hsh : ({ ps with fs := fs' }.setGprTag rd .conc).fs.readReg64 (.gpr idx) =
              ((((fastStateToState ps.fs).writeReg64 rd v).orFpsr fl).advancePC).readReg64 (.gpr idx) := by
            rw [hgt]; exact FastState.readReg64_eq hfs' (.gpr idx)
          rw [hsh, hwr_same (fastStateToState ps.fs) idx h31, hwr_same s idx h31]
          by_cases heq : rd = .gpr idx
          · subst heq
            have htg := PartialFastState.getGprTag_setGprTag_same { ps with fs := fs' } (.gpr idx) .conc h31
            rw [htg]; simp [RegTag.Agrees]
          · have htg : ({ ps with fs := fs' }.setGprTag rd .conc).getGprTag (.gpr idx) =
                ps.getGprTag (.gpr idx) :=
              PartialFastState.getGprTag_setGprTag_ne { ps with fs := fs' } heq .conc
            rw [htg, hgt]
            simp only [heq, ↓reduceIte]
            exact hag.gprs idx h31
        vregs := fun idx => by
          rw [hgt]; dsimp only
          have hsh : fs'.readVReg128 idx = ps.fs.readVReg128 idx :=
            (FastState.readVReg128_eq hfs' idx).trans (hvr_eq (fastStateToState ps.fs) idx)
          have hre : (((s.writeReg64 rd v).orFpsr fl).advancePC).readVReg128 idx = s.readVReg128 idx :=
            hvr_eq s idx
          rw [hsh, hre]; exact hag.vregs idx
        sp := by rw [hgt]; exact hfs'.sp.trans ((hsp_eq _).trans (hag.sp.trans (hsp_eq _).symm))
        pc := by
          rw [hgt]; dsimp only
          exact hfs'.pc.trans ((hpc_eq (fastStateToState ps.fs)).trans (by rw [hpc_eq s]; exact congrArg (· + 4#64) hag.pc))
        pstate := fun hnp => by
          rw [hgt] at hnp ⊢
          exact hfs'.pstate.trans ((hps_eq _).trans ((hag.pstate hnp).trans (hps_eq _).symm))
        fpsr := fun hnf => by
          rw [hgt] at hnf ⊢; dsimp only
          exact hfs'.fpsr.trans ((hfpsr_eq (fastStateToState ps.fs)).trans (by rw [hfpsr_eq s]; exact congrArg (· ||| fl) (hag.fpsr hnf)))
        mem := hmem_ag'
        tpidrEl0 := by rw [hgt]; exact hfs'.tpidrEl0.trans ((htp_eq _).trans (hag.tpidrEl0.trans (htp_eq _).symm))
        brkStart := by
          rw [hgt]; exact hfs'.brkStart.trans
            ((congrArg (·.brkStart) (hos_eq _)).trans (hag.brkStart.trans (congrArg (·.brkStart) (hos_eq _)).symm))
        brk := by
          rw [hgt]; exact hfs'.brk.trans
            ((congrArg (·.brk) (hos_eq _)).trans (hag.brk.trans (congrArg (·.brk) (hos_eq _)).symm))
        physMemAvail := by
          rw [hgt]; exact hfs'.physMemAvail.trans
            ((congrArg (·.physMemAvail) (hos_eq _)).trans (hag.physMemAvail.trans (congrArg (·.physMemAvail) (hos_eq _)).symm))
        fs := by
          rw [hgt]; dsimp only
          have hsf : (((s.writeReg64 rd v).orFpsr fl).advancePC).fs = s.fs := congrArg (·.fs) (hos_eq s)
          rw [hsf]; exact hfs_ag
        exclFails := by rw [hgt]; exact hfs'.exclFails.trans ((hex_eq _).trans (hag.exclFails.trans (hex_eq _).symm))
        trace := by
          rw [hgt]; exact hfs'.trace.trans
            ((congrArg (·.trace) (hos_eq _)).trans (hag.trace.trans (congrArg (·.trace) (hos_eq _)).symm))
        status := by rw [hgt]; exact hfs'.status.trans ((hst_eq _).trans (hag.status.trans (hst_eq _).symm))
        sigAltStack := by
          rw [hgt]; exact hfs'.sigAltStack.trans
            ((congrArg (·.sigAltStack) (hos_eq _)).trans (hag.sigAltStack.trans (congrArg (·.sigAltStack) (hos_eq _)).symm))
        sigInv := by
          unfold PartialSigStateInv CpuState.sigPending CpuState.sigMask
          rw [congrArg (·.sigPending) (hos_eq s), congrArg (·.sigMask) (hos_eq s)]
          exact hag.sigInv }
  refine ⟨hag_res, ?_, ?_, ?_⟩
  · rw [hmem_s]; exact keepsFrozen_refl _
  · rw [hmem_s]; exact guardedPreserved_refl _ _
  · apply guardedStaticMapped_setGprTag'
    apply guardedStaticMapped_congr_perm _ _ hgm
    · rfl
    · intro a _ hm; simp only [FastMem.perm, hcell] at hm ⊢; exact hm

private theorem partial_of_ghost_setPState_orFpsr
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State} {fs' : FastState}
    {p : PState} {fl : BitVec 32}
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (hfs' : fs'.Agrees ((((fastStateToState ps.fs).setPState p).orFpsr fl).advancePC)) :
    ({ ps with fs := fs', pstatePoison := false }).Agrees ρ (((s.setPState p).orFpsr fl).advancePC) ∧
    s.mem.KeepsFrozen (((s.setPState p).orFpsr fl).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (((s.setPState p).orFpsr fl).advancePC).mem ∧
    GuardedStaticMapped { ps with fs := fs', pstatePoison := false } := by
  have hcell : ∀ a : BitVec 64, fs'.mem.cellAt a = ps.fs.mem.cellAt a := fun a => hfs'.mem a
  have hmem_ag : MemAgrees ρ { ps with fs := fs', pstatePoison := false } s.mem :=
    memAgrees_congr_cellAt (ps' := { ps with fs := fs', pstatePoison := false }) hag.mem hcell rfl rfl rfl rfl
  have hfs_ag : fs'.fs.Agrees s.fs :=
    ⟨fun q hq => (hfs'.fs.1 q hq).trans (hag.fs.1 q hq), hfs'.fs.2.1.trans hag.fs.2.1,
     fun fd => (hfs'.fs.2.2 fd).trans (hag.fs.2.2 fd)⟩
  refine ⟨{
    gprs := fun idx h31 => by
      dsimp only
      have hsh : fs'.readReg64 (.gpr idx) = ps.fs.readReg64 (.gpr idx) :=
        (FastState.readReg64_eq hfs' (.gpr idx)).trans (FastState.readReg64_eq (fastStateToState_agrees ps.fs) (.gpr idx)).symm
      rw [hsh]; exact hag.gprs idx h31
    vregs := fun idx => by
      dsimp only
      have hsh : fs'.readVReg128 idx = ps.fs.readVReg128 idx :=
        FastState.readVReg128_eq hfs' idx
      rw [hsh]; exact hag.vregs idx
    sp := hfs'.sp.trans hag.sp
    pc := hfs'.pc.trans (by dsimp only [CpuState.advancePC, CpuState.orFpsr, CpuState.setPState, fastStateToState]; rw [hag.pc])
    pstate := fun _ => hfs'.pstate
    fpsr := fun hnf => hfs'.fpsr.trans (by dsimp only [CpuState.advancePC, CpuState.orFpsr, CpuState.setPState, fastStateToState]; rw [hag.fpsr hnf])
    mem := hmem_ag
    tpidrEl0 := hfs'.tpidrEl0.trans hag.tpidrEl0
    brkStart := hfs'.brkStart.trans hag.brkStart
    brk := hfs'.brk.trans hag.brk
    physMemAvail := hfs'.physMemAvail.trans hag.physMemAvail
    fs := hfs_ag
    exclFails := hfs'.exclFails.trans hag.exclFails
    trace := hfs'.trace.trans hag.trace
    status := hfs'.status.trans hag.status
    sigAltStack := hfs'.sigAltStack.trans hag.sigAltStack
    sigInv := hag.sigInv },
    keepsFrozen_refl _, guardedPreserved_refl _ _, ?_⟩
  apply guardedStaticMapped_congr_perm _ _ hgm
  · rfl
  · intro a _ hm; simp only [FastMem.perm, hcell] at hm ⊢; exact hm

/-! ## 2. BitVec, ALU, Bitfield, and SIMD Lane Congruence Lemmas -/

private theorem conditionHolds_eq_of_al_nv {cond : CondCode} {p1 p2 : PState}
    (h : (cond == .AL || cond == .NV) = true) :
    ConditionHolds cond p1 = true ∧ ConditionHolds cond p2 = true := by
  cases cond <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl⟩

private theorem conditionHolds_agree {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (hag : ps.Agrees ρ s) {cond : CondCode}
    (hok : (!(cond == .AL || cond == .NV) && ps.pstatePoison) = false) :
    ConditionHolds cond ps.fs.pstate = ConditionHolds cond s.pstate := by
  by_cases hal : (cond == .AL || cond == .NV) = true
  · obtain ⟨h1, h2⟩ := conditionHolds_eq_of_al_nv (p1 := ps.fs.pstate) (p2 := s.pstate) hal
    rw [h1, h2]
  · simp only [Bool.eq_false_iff.mpr hal, Bool.not_false, Bool.true_and] at hok
    rw [hag.pstate hok]

private theorem shiftVal_64_zero (v : BitVec 64) (sh : ShiftType) :
    shiftVal .W64 v sh 0 = v := by
  cases sh with
  | LSL | LSR | ASR => simp [shiftVal, shift64]
  | ROR =>
    simp only [shiftVal, shift64, Nat.zero_mod]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.getLsbD_rotateRight, hk]

private theorem shiftVal_32_zero (v : BitVec 64) (sh : ShiftType) :
    shiftVal .W32 v sh 0 = (v.truncate 32).zeroExtend 64 := by
  cases sh with
  | LSL | LSR | ASR => simp [shiftVal, shift32]
  | ROR =>
    simp only [shiftVal, shift32, Nat.zero_mod]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.getLsbD_rotateRight, hk]

private theorem extendVal_eq_of_lowBytes {ρ : Nat → BitVec 64} {n : Nat}
    {xSh xRe : BitVec 64} {t : RegTag} {w : Width} {ext : ExtendType} {amount : Nat}
    (ha : RegTag.Agrees ρ n xSh xRe t)
    (hc : (match ext with
      | .UXTB | .SXTB => regTagLowBytesConc t 1
      | .UXTH | .SXTH => regTagLowBytesConc t 2
      | .UXTW | .SXTW => regTagLowBytesConc t 4
      | .UXTX | .SXTX => t == .conc) = true) :
    extendVal w xSh ext amount = extendVal w xRe ext amount := by
  cases ext with
  | UXTB | SXTB =>
    have h8 := bv64_truncate_eq_of_low_bytes (n := 1) (by omega)
      (regTagLowBytesConc_eq ha (by omega) hc)
    simp only [extendVal, h8]
  | UXTH | SXTH =>
    have h16 := bv64_truncate_eq_of_low_bytes (n := 2) (by omega)
      (regTagLowBytesConc_eq ha (by omega) hc)
    simp only [extendVal, h16]
  | UXTW | SXTW =>
    have h32 := bv64_truncate_eq_of_low_bytes (n := 4) (by omega)
      (regTagLowBytesConc_eq ha (by omega) hc)
    simp only [extendVal, h32]
  | UXTX | SXTX =>
    simp only [beq_iff_eq] at hc; subst hc
    rw [show xRe = xSh from ha]

private theorem extendVal_64_x_zero (v : BitVec 64) {ext : ExtendType}
    (he : (ext == .UXTX || ext == .SXTX) = true) :
    extendVal .W64 v ext 0 = v := by
  cases ext <;> first | exact absurd he (by decide) | simp [extendVal]

private theorem evalLogical_pstate_indep (w : Width) (op : LogicalOp) (x y : BitVec 64)
    (p1 p2 : PState) :
    evalLogical w op x y p1 = evalLogical w op x y p2 := by
  cases w <;> rfl

private theorem bv64_movk_byte_agrees {ρ : Nat → BitVec 64} {n : Nat}
    {oldSh oldRe : BitVec 64} {tag : RegTag} (ha : RegTag.Agrees ρ n oldSh oldRe tag)
    (imm16 : BitVec 16) {hw : Nat} (hhw : hw = 0 ∨ hw = 16 ∨ hw = 32 ∨ hw = 48) :
    let shifted : BitVec 64 := (imm16.zeroExtend 64) <<< hw
    let clearMask := ~~~(65535#64 <<< hw)
    let resSh := (oldSh &&& clearMask) ||| shifted
    let resRe := (oldRe &&& clearMask) ||| shifted
    let bs := tag.toByteTag8
    let byteIdx := hw / 8
    let tag' := regTagOfFn fun i => if i == byteIdx || i == byteIdx + 1 then .conc else bs.get i
    RegTag.Agrees ρ n resSh resRe tag' := by
  have hb := regTag_toByteTag8_agrees ha
  apply regTagOfFn_agrees
  intro j hj
  have hbit_cm : ∀ k < 64, (~~~(65535#64 <<< hw)).getLsbD k = !decide (hw ≤ k ∧ k < hw + 16) := by
    intro k hk
    rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hge : hw ≤ k
    · by_cases hlt : k < hw + 16
      · have hsub : k - hw < 16 := by omega
        have h1 : (65535#64 : BitVec 64).getLsbD (k - hw) = true := by
          have hk16 : k - hw < 16 := hsub
          match k - hw, hk16 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
          | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
          | m + 16, h => exact absurd h (by omega)
        simp [hge, hlt, h1, show ¬ (k < hw) by omega]
      · have hsub : 16 ≤ k - hw := by omega
        have h0 : (65535#64 : BitVec 64).getLsbD (k - hw) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 65535 / 2 ^ (k - hw) = 0 := Nat.div_eq_of_lt (by
            have hpow : 2 ^ 16 ≤ 2 ^ (k - hw) := Nat.pow_le_pow_right (by omega) hsub
            omega)
          simp [hdiv]
        simp [hge, hlt, h0, show ¬ (k < hw) by omega]
    · simp [hge, show k < hw by omega]
  have hbit_sh : ∀ k < 64, ¬ (hw ≤ k ∧ k < hw + 16) →
      ((imm16.zeroExtend 64) <<< hw).getLsbD k = false := by
    intro k hk hnot
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : hw ≤ k
    · simp only [hk, show ¬ (k < hw) by omega, decide_true, decide_false, Bool.true_and,
        Bool.not_false, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show k - hw < 64 by omega]
      exact bv_getLsbD_ge imm16 (by omega)
    · simp [show k < hw by omega]
  by_cases hhit : (j == hw / 8 || j == hw / 8 + 1) = true
  · simp only [hhit, ↓reduceIte, ByteTag.Agrees]
    apply BitVec.eq_of_getLsbD_eq; intro b hb8
    simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and]
    have hin : hw ≤ 8 * j + b ∧ 8 * j + b < hw + 16 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hhit
      rcases hhw with rfl | rfl | rfl | rfl <;> omega
    rw [hbit_cm (8 * j + b) (by omega)]
    simp [hin]
  · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte]
    have hout : ∀ b < 8, ¬ (hw ≤ 8 * j + b ∧ 8 * j + b < hw + 16) := by
      intro b hb8
      have hhitF := Bool.eq_false_iff.mpr hhit
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hhitF
      rcases hhw with rfl | rfl | rfl | rfl <;> omega
    have hbyte_eq : ∀ v : BitVec 64,
        ((v &&& ~~~(65535#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw)).extractLsb' (8 * j) 8 =
        v.extractLsb' (8 * j) 8 := by
      intro v
      apply BitVec.eq_of_getLsbD_eq; intro b hb8
      simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_and]
      rw [hbit_cm (8 * j + b) (by omega), hbit_sh (8 * j + b) (by omega) (hout b hb8)]
      simp [hout b hb8]
    rw [hbyte_eq oldSh, hbyte_eq oldRe]
    exact hb j hj

private theorem bv64_mask_getLsbD {len k : Nat} (hlen : len ≤ 64) (_hk : k < 64) :
    (BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)).getLsbD k = decide (k < len) := by
  have h2_64 : 2 ^ 64 = 18446744073709551616 := rfl
  have hle : 2 ^ len ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hlen
  have hpos : 0 < 2 ^ len := Nat.two_pow_pos len
  have hsh : Nat.shiftLeft 1 len = 2 ^ len := by
    change 1 <<< len = 2 ^ len; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh]
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
  by_cases hkl : k < len
  · simp only [hkl, decide_true]
    have hpow : 2 ^ len = 2 ^ k * 2 ^ (len - k) := by rw [← Nat.pow_add]; congr 1; omega
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (2 ^ len - 1) / 2 ^ k = 2 ^ (len - k) - 1 := by
      have h1 : 2 ^ len - 1 = 2 ^ k * (2 ^ (len - k) - 1) + (2 ^ k - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← hpow]
        have := Nat.two_pow_pos (len - k)
        have : 2 ^ k ≤ 2 ^ len := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [h1, Nat.mul_add_div h2k, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv]
    have heven : 2 ^ (len - k) % 2 = 0 := by
      have h1 : len - k = (len - k - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; omega
    have hge2 : 2 ≤ 2 ^ (len - k) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ len - k by omega); omega
    simp [show (2 ^ (len - k) - 1) % 2 = 1 by omega]
  · simp only [hkl, decide_false]
    have hpow : 2 ^ len ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : (2 ^ len - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private theorem evalBitfield_eq_of_bits_eq {w : Width} {op : BitfieldOp}
    {dst1 dst2 src1 src2 : BitVec 64} {immr imms : Nat}
    (hop : op = .UBFM ∨ op = .SBFM)
    (hle : immr ≤ imms)
    (hmax : imms ≤ match w with | .W64 => 63 | .W32 => 31)
    (hbits : ∀ k, immr ≤ k → k ≤ imms → src1.getLsbD k = src2.getLsbD k) :
    evalBitfield w op dst1 src1 immr imms = evalBitfield w op dst2 src2 immr imms := by
  cases w with
  | W64 =>
    dsimp only at hmax
    have himmr_mod : immr % 64 = immr := Nat.mod_eq_of_lt (by omega)
    have himms_mod : imms % 64 = imms := Nat.mod_eq_of_lt (by omega)
    unfold evalBitfield; dsimp only
    rw [himmr_mod, himms_mod]
    split
    · rename_i hc1
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_ushiftRight]
      by_cases hsum : immr + k < 64
      · exact hbits (immr + k) (by omega) (by omega)
      · rw [bv_getLsbD_ge src1 (by omega), bv_getLsbD_ge src2 (by omega)]
    · split
      · rename_i hc2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc2
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.getLsbD_sshiftRight, show ¬ (64 ≤ k) by omega, decide_false,
          Bool.not_false, Bool.true_and]
        by_cases hsum : immr + k < 64
        · simp only [hsum, ↓reduceIte]; exact hbits (immr + k) (by omega) (by omega)
        · simp only [hsum, ↓reduceIte, BitVec.msb_eq_getLsbD_last]
          exact hbits 63 (by omega) (by omega)
      · split
        · rename_i hc3; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc3; omega
        · have hextr : (src1 >>> immr &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms - immr + 1) - 1)) =
              (src2 >>> immr &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms - immr + 1) - 1)) := by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
              bv64_mask_getLsbD (show imms - immr + 1 ≤ 64 by omega) hk]
            by_cases hkl : k < imms - immr + 1
            · simp only [hkl, decide_true, Bool.and_true]
              exact hbits (immr + k) (by omega) (by omega)
            · simp [hkl]
          rcases hop with rfl | rfl
          · dsimp only; rw [hextr]
          · dsimp only; rw [hextr, hbits imms hle (Nat.le_refl _)]
  | W32 =>
    dsimp only at hmax
    have himmr_mod : immr % 32 = immr := Nat.mod_eq_of_lt (by omega)
    have himms_mod : imms % 32 = imms := Nat.mod_eq_of_lt (by omega)
    unfold evalBitfield; dsimp only
    rw [himmr_mod, himms_mod]
    split
    · rename_i hc1
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      by_cases hk32 : k < 32
      · simp only [hk, hk32, decide_true, Bool.true_and]
        by_cases hsum : immr + k < 32
        · simp only [show immr + k < 64 by omega, show immr + k < 32 by omega, decide_true, Bool.true_and]
          exact hbits (immr + k) (by omega) (by omega)
        · simp only [show ¬ (immr + k < 32) by omega, decide_false, Bool.false_and]
      · simp [hk32]
    · split
      · rename_i hc2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc2
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_sshiftRight, hk, decide_true, Bool.true_and]
        by_cases hk32 : k < 32
        · simp only [show ¬ (32 ≤ k) by omega, decide_false, Bool.not_false, Bool.true_and]
          by_cases hsum : immr + k < 32
          · simp only [hsum, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
            exact hbits (immr + k) (by omega) (by omega)
          · simp only [hsum, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth,
              show 31 < 32 by omega, decide_true, Bool.true_and]
            exact hbits 31 (by omega) (by omega)
        · simp [show 32 ≤ k by omega]
      · split
        · rename_i hc3; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc3; omega
        · have hsrcW_bits : ∀ k, immr ≤ k → k ≤ imms →
              ((src1.truncate 32).zeroExtend 64).getLsbD k = ((src2.truncate 32).zeroExtend 64).getLsbD k := by
            intro k hk1 hk2
            simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
              show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and, hbits k hk1 hk2]
          have hextr : (((src1.truncate 32).zeroExtend 64) >>> immr &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms - immr + 1) - 1)) =
              (((src2.truncate 32).zeroExtend 64) >>> immr &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms - immr + 1) - 1)) := by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
              bv64_mask_getLsbD (show imms - immr + 1 ≤ 64 by omega) hk]
            by_cases hkl : k < imms - immr + 1
            · simp only [hkl, decide_true, Bool.and_true]
              exact hsrcW_bits (immr + k) (by omega) (by omega)
            · simp [hkl]
          rcases hop with rfl | rfl
          · dsimp only; rw [hextr]
          · dsimp only; rw [hextr, hsrcW_bits imms hle (Nat.le_refl _)]

private theorem bv128_mask_getLsbD {n k : Nat} (hn : n ≤ 64) (_hk : k < 128) :
    ((1#128 <<< n) - 1#128 : BitVec 128).getLsbD k = decide (k < n) := by
  have h2_128 : 2 ^ 128 = 340282366920938463463374607431768211456 := rfl
  have h2_64 : 2 ^ 64 = 18446744073709551616 := rfl
  have hle64 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hn
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt128 : 2 ^ n < 2 ^ 128 := by omega
  have hpow : ((1#128 <<< n) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : 1 % 2 ^ 128 = 1 := by decide
    rw [h1, Nat.one_mul, Nat.mod_eq_of_lt hlt128, Nat.mod_eq_of_lt (show 2 ^ n - 1 < 2 ^ 128 by omega)]
    have heq : 2 ^ 128 - 1 + 2 ^ n = (2 ^ n - 1) + 2 ^ 128 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hpow]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
  by_cases hke : k < n
  · simp only [hke, decide_true]
    have hp : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add]; congr 1; omega
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (2 ^ n - 1) / 2 ^ k = 2 ^ (n - k) - 1 := by
      have h1 : 2 ^ n - 1 = 2 ^ k * (2 ^ (n - k) - 1) + (2 ^ k - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← hp]
        have := Nat.two_pow_pos (n - k)
        have hle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [h1, Nat.mul_add_div h2k, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv]
    have heven : 2 ^ (n - k) % 2 = 0 := by
      have h1 : n - k = (n - k - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; omega
    have hge2 : 2 ≤ 2 ^ (n - k) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ n - k by omega); omega
    simp [show (2 ^ (n - k) - 1) % 2 = 1 by omega]
  · simp only [hke, decide_false]
    have hpow2 : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : (2 ^ n - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private theorem fastRangeLoop_congr {β : Type} (start stop : Nat) (init : β)
    {f1 f2 : Nat → β → β} (h : ∀ i, start ≤ i → i < stop → ∀ acc, f1 i acc = f2 i acc) :
    fastRangeLoop start stop init f1 = fastRangeLoop start stop init f2 := by
  unfold fastRangeLoop
  have hgen : ∀ (xs : List Nat) (acc : β), (∀ i ∈ xs, start ≤ i ∧ i < stop) →
      xs.foldl (fun acc i => f1 i acc) acc = xs.foldl (fun acc i => f2 i acc) acc := by
    intro xs; induction xs with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hxs
      have hx := hxs x (List.mem_cons_self ..)
      simp only [List.foldl_cons, h x hx.1 hx.2 acc]
      exact ih _ (fun i hi => hxs i (List.mem_cons_of_mem _ hi))
  exact hgen _ init (fun i hi => by
    rw [List.mem_range'] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    omega)

private theorem getSimdLane_eq_of_truncate64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {esize idx : Nat}
    (hb : (idx + 1) * esize ≤ 64) :
    getSimdLane v1 esize idx = getSimdLane v2 esize idx := by
  have he64 : esize ≤ 64 := by
    have : 1 * esize ≤ (idx + 1) * esize := Nat.mul_le_mul_right esize (by omega)
    omega
  unfold getSimdLane
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, bv128_mask_getLsbD he64 hk]
  by_cases hke : k < esize
  · simp only [hke, decide_true, Bool.and_true]
    have hlt64 : idx * esize + k < 64 := by
      have : idx * esize + esize = (idx + 1) * esize := by rw [Nat.succ_mul]
      omega
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD (idx * esize + k)) ht
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hlt64, decide_true, Bool.true_and] at h1
    exact h1
  · simp [hke]

private theorem zipSimdLanes_false_eq_of_truncate64 {esize : Nat} {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes false esize vn1 vm1 f = zipSimdLanes false esize vn2 vm2 f := by
  rw [← fastZipSimdLanes_eq, ← fastZipSimdLanes_eq]
  unfold fastZipSimdLanes; dsimp only
  apply fastRangeLoop_congr; intro i _ hi acc
  simp only [Bool.false_eq_true, ↓reduceIte] at hi
  have hb : (i + 1) * esize ≤ 64 := by rcases he with rfl | rfl | rfl | rfl <;> omega
  have h1 : (vn1 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = getSimdLane vn1 esize i := rfl
  have h2 : (vm1 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = getSimdLane vm1 esize i := rfl
  have h3 : (vn2 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = getSimdLane vn2 esize i := rfl
  have h4 : (vm2 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = getSimdLane vm2 esize i := rfl
  rw [h1, h2, h3, h4, getSimdLane_eq_of_truncate64 hn hb, getSimdLane_eq_of_truncate64 hm hb]

private theorem anyZipSimdLane_false_eq_of_truncate64 {esize : Nat} {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (p : BitVec 128 → BitVec 128 → Bool) :
    anyZipSimdLane false esize vn1 vm1 p = anyZipSimdLane false esize vn2 vm2 p := by
  unfold anyZipSimdLane; dsimp only
  apply list_any_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [Bool.false_eq_true, ↓reduceIte] at hi
  have hb : (i + 1) * esize ≤ 64 := by rcases he with rfl | rfl | rfl | rfl <;> omega
  rw [getSimdLane_eq_of_truncate64 hn hb, getSimdLane_eq_of_truncate64 hm hb]

private theorem bv2_esize_cases (size : BitVec 2) :
    8 <<< size.toNat = 8 ∨ 8 <<< size.toNat = 16 ∨ 8 <<< size.toNat = 32 ∨ 8 <<< size.toNat = 64 := by
  have hlt := size.isLt
  match size.toNat, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem bv128_trunc64_and (a b : BitVec 128) :
    (a &&& b).truncate 64 = a.truncate 64 &&& b.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate, hk]

private theorem bv128_trunc64_or (a b : BitVec 128) :
    (a ||| b).truncate 64 = a.truncate 64 ||| b.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate, hk]

private theorem bv128_trunc64_xor (a b : BitVec 128) :
    (a ^^^ b).truncate 64 = a.truncate 64 ^^^ b.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate, hk]

private theorem bv128_trunc64_not (a : BitVec 128) :
    (~~~a).truncate 64 = ~~~(a.truncate 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate, hk]

private theorem evalSimdThreeSameExt_false_eq_of_truncate64 (u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (vd : BitVec 128) {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64) :
    evalSimdThreeSameExt false u size opcode vd vn1 vm1 =
    evalSimdThreeSameExt false u size opcode vd vn2 vm2 := by
  have he := bv2_esize_cases size
  unfold evalSimdThreeSameExt; dsimp only
  by_cases h1 : (opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2)) = true
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : (size == 0b10#2) = true
    · simp only [hs, ↓reduceIte]; congr 1; congr 1
      simp only [bv128_trunc64_xor, bv128_trunc64_and, hn, hm]
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]; congr 1; congr 1
      simp only [bv128_trunc64_xor, bv128_trunc64_and, bv128_trunc64_not, hn, hm]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2) = true
    · simp only [h2, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : ((opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !false)) = true
      · simp only [h3, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!(size == 0b11#2 && !false) &&
            (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5)) = true
        · simp only [h4, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : ((opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2) = true
          · simp only [h5, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
          · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : ((opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2) = true
            · simp only [h6, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
            · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (opcode == 0b10010#5 && size != 0b11#2) = true
              · simp only [h7, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
              · simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte]
                by_cases h8 : (opcode == 0b10011#5 && !u && size != 0b11#2) = true
                · simp only [h8, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
                · simp only [Bool.eq_false_iff.mpr h8, Bool.false_eq_true, ↓reduceIte]
                  by_cases h9 : (opcode == 0b10011#5 && u && size == 0b00#2) = true
                  · simp only [h9, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm (Or.inl rfl)]
                  · simp only [Bool.eq_false_iff.mpr h9, Bool.false_eq_true, ↓reduceIte]
                    by_cases h10 : ((opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) = true
                    · simp only [h10, ↓reduceIte]
                      have hne3 : size.toNat ≠ 3 := by
                        simp only [Bool.and_eq_true, bne_iff_ne] at h10
                        intro h3s; exact h10.2 (BitVec.eq_of_toNat_eq h3s)
                      have hsz : size = 0b00#2 ∨ size = 0b01#2 ∨ size = 0b10#2 := by
                        have hlt : size.toNat < 4 := size.isLt
                        by_cases h0 : size.toNat = 0
                        · exact Or.inl (BitVec.eq_of_toNat_eq h0)
                        · by_cases h1' : size.toNat = 1
                          · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1'))
                          · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (show size.toNat = 2 by omega)))
                      have hfold : ∀ (xs : List Nat) (acc : BitVec 128),
                          (∀ i ∈ xs, i < 64 / (8 <<< size.toNat)) →
                          xs.foldl (fun acc i =>
                            let elems := 64 / (8 <<< size.toNat)
                            let half := elems / 2
                            let src := if i < half then vn1 else vm1
                            let j := if i < half then i else i - half
                            let a := getSimdLane src (8 <<< size.toNat) (2 * j)
                            let b := getSimdLane src (8 <<< size.toNat) (2 * j + 1)
                            let v1 := if u then simdLaneUInt (8 <<< size.toNat) a else simdLaneSInt (8 <<< size.toNat) a
                            let v2 := if u then simdLaneUInt (8 <<< size.toNat) b else simdLaneSInt (8 <<< size.toNat) b
                            let lane := intToSimdLane (8 <<< size.toNat) (if (opcode == 0b10100#5) then max v1 v2 else min v1 v2)
                            acc ||| lane <<< (i * (8 <<< size.toNat))) acc =
                          xs.foldl (fun acc i =>
                            let elems := 64 / (8 <<< size.toNat)
                            let half := elems / 2
                            let src := if i < half then vn2 else vm2
                            let j := if i < half then i else i - half
                            let a := getSimdLane src (8 <<< size.toNat) (2 * j)
                            let b := getSimdLane src (8 <<< size.toNat) (2 * j + 1)
                            let v1 := if u then simdLaneUInt (8 <<< size.toNat) a else simdLaneSInt (8 <<< size.toNat) a
                            let v2 := if u then simdLaneUInt (8 <<< size.toNat) b else simdLaneSInt (8 <<< size.toNat) b
                            let lane := intToSimdLane (8 <<< size.toNat) (if (opcode == 0b10100#5) then max v1 v2 else min v1 v2)
                            acc ||| lane <<< (i * (8 <<< size.toNat))) acc := by
                        intro xs
                        induction xs with
                        | nil => intro acc _; rfl
                        | cons x xs ih =>
                          intro acc hxs
                          simp only [List.foldl_cons]
                          have hx : x < 64 / (8 <<< size.toNat) := hxs x (List.mem_cons_self ..)
                          have h2j0 : (2 * (if x < 64 / (8 <<< size.toNat) / 2 then x else x - 64 / (8 <<< size.toNat) / 2) + 1) * (8 <<< size.toNat) ≤ 64 := by
                            rcases hsz with rfl | rfl | rfl <;>
                              (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                                show 8 <<< (0b10#2).toNat = 32 from rfl] at hx ⊢; split <;> omega)
                          have h2j1 : (2 * (if x < 64 / (8 <<< size.toNat) / 2 then x else x - 64 / (8 <<< size.toNat) / 2) + 1 + 1) * (8 <<< size.toNat) ≤ 64 := by
                            rcases hsz with rfl | rfl | rfl <;>
                              (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                                show 8 <<< (0b10#2).toNat = 32 from rfl] at hx ⊢; split <;> omega)
                          have hsrc_tr : (if x < 64 / (8 <<< size.toNat) / 2 then vn1 else vm1).truncate 64 =
                              (if x < 64 / (8 <<< size.toNat) / 2 then vn2 else vm2).truncate 64 := by
                            split <;> assumption
                          rw [getSimdLane_eq_of_truncate64 hsrc_tr h2j0,
                              getSimdLane_eq_of_truncate64 hsrc_tr h2j1]
                          exact ih _ (fun i hi => hxs i (List.mem_cons_of_mem _ hi))
                      congr 1
                      exact hfold (List.range (64 / (8 <<< size.toNat))) 0#128 (fun i hi => List.mem_range.mp hi)
                    · simp only [Bool.eq_false_iff.mpr h10, Bool.false_eq_true, ↓reduceIte]
                      by_cases h11 : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = true
                      · simp only [h11, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_truncate64 hn hm he]
                      · simp only [Bool.eq_false_iff.mpr h11, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdThreeSameExtSatFlags_false_eq_of_truncate64 (u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64) :
    evalSimdThreeSameExtSatFlags false u size opcode vn1 vm1 =
    evalSimdThreeSameExtSatFlags false u size opcode vn2 vm2 := by
  have he := bv2_esize_cases size
  unfold evalSimdThreeSameExtSatFlags; dsimp only
  by_cases h1 : ((opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !false)) = true
  · simp only [h1, ↓reduceIte]; rw [anyZipSimdLane_false_eq_of_truncate64 hn hm he]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!(size == 0b11#2 && !false) && (opcode == 0b01001#5 || opcode == 0b01011#5)) = true
    · simp only [h2, ↓reduceIte]; rw [anyZipSimdLane_false_eq_of_truncate64 hn hm he]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = true
      · simp only [h3, ↓reduceIte]; rw [anyZipSimdLane_false_eq_of_truncate64 hn hm he]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]

private theorem extractByte_getSimdLane (v : BitVec 128) {eb idx j : Nat}
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbound : idx * eb + eb ≤ 16) (hj : j < 16) :
    (getSimdLane v (8 * eb) idx).extractLsb' (8 * j) 8 =
    if j < eb then v.extractLsb' (8 * (idx * eb + j)) 8 else 0#8 := by
  have he64 : 8 * eb ≤ 64 := by rcases heb with rfl | rfl | rfl | rfl <;> omega
  have hmul : idx * (8 * eb) = 8 * (idx * eb) := by rw [Nat.mul_left_comm]
  unfold getSimdLane
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hje : j < eb
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, bv128_mask_getLsbD he64 (show 8 * j + b < 128 by omega),
      show 8 * j + b < 8 * eb by omega, Bool.and_true]
    exact congrArg v.getLsbD (by omega)
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.getLsbD_and, bv128_mask_getLsbD he64 (show 8 * j + b < 128 by omega),
      show ¬ (8 * j + b < 8 * eb) by omega, decide_false, Bool.and_false, BitVec.getLsbD_zero]

private theorem extractByte_mapSimdLanes_const (q : Bool) {eb : Nat} (elem : BitVec 128)
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) (hq : ¬ (eb = 8 ∧ q = false))
    {j : Nat} (hj : j < 16) :
    (mapSimdLanes q (8 * eb) 0#128 (fun _ => elem)).extractLsb' (8 * j) 8 =
    if j < (if q then 16 else 8) then elem.extractLsb' (8 * (j % eb)) 8 else 0#8 := by
  have he64 : 8 * eb ≤ 64 := by rcases heb with rfl | rfl | rfl | rfl <;> omega
  have hpos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> omega
  rw [← fastMapSimdLanes_eq]
  unfold fastMapSimdLanes fastRangeLoop; dsimp only
  have hnum : (if q then 128 else 64) / (8 * eb) = (if q then 16 else 8) / eb := by
    cases q <;> rcases heb with rfl | rfl | rfl | rfl <;> rfl
  have hfold_bit : ∀ (xs : List Nat) (acc : BitVec 128) (b : Nat), b < 8 →
      (xs.foldl (fun acc i => acc ||| ((elem &&& ((1#128 <<< (8 * eb)) - 1#128)) <<< (i * (8 * eb)))) acc).getLsbD (8 * j + b) =
      (acc.getLsbD (8 * j + b) || (decide (j / eb ∈ xs) && elem.getLsbD (8 * (j % eb) + b))) := by
    intro xs
    induction xs with
    | nil => intro acc b _; simp
    | cons x xs ih =>
      intro acc b hb
      simp only [List.foldl_cons, ih _ b hb, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_and, List.mem_cons]
      have h8jb : 8 * j + b < 128 := by omega
      by_cases hst : x = j / eb
      · subst hst
        have hmx : (j / eb) * (8 * eb) = 8 * ((j / eb) * eb) := by rw [Nat.mul_left_comm]
        have hdm : (j / eb) * eb + j % eb = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j eb
        have hml := Nat.mod_lt j hpos
        have hlo : (j / eb) * (8 * eb) ≤ 8 * j + b := by omega
        have hhi : 8 * j + b - (j / eb) * (8 * eb) = 8 * (j % eb) + b := by omega
        have hlt_eb : 8 * (j % eb) + b < 8 * eb := by omega
        simp only [h8jb, decide_true, Bool.true_and, show ¬ (8 * j + b < (j / eb) * (8 * eb)) by omega,
          decide_false, Bool.not_false, hhi, bv128_mask_getLsbD he64 (show 8 * (j % eb) + b < 128 by omega),
          hlt_eb, Bool.and_true, true_or]
        cases acc.getLsbD (8 * j + b) <;> cases decide (j / eb ∈ xs) <;> cases elem.getLsbD (8 * (j % eb) + b) <;> rfl
      · have hmx : x * (8 * eb) = 8 * (x * eb) := by rw [Nat.mul_left_comm]
        have hterm : ((decide (8 * j + b < 128) && !decide (8 * j + b < x * (8 * eb))) &&
            (elem.getLsbD (8 * j + b - x * (8 * eb)) &&
             ((1#128 <<< (8 * eb)) - 1#128).getLsbD (8 * j + b - x * (8 * eb)))) = false := by
          by_cases hlt' : 8 * j + b < x * (8 * eb)
          · simp [hlt']
          · have hge : 8 * eb ≤ 8 * j + b - x * (8 * eb) := by
              have hdm : (j / eb) * eb + j % eb = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j eb
              have hml := Nat.mod_lt j hpos
              have hxlt : x < j / eb := by
                by_cases hxgt : j / eb < x
                · exfalso
                  have h1 : (j / eb + 1) * eb ≤ x * eb := Nat.mul_le_mul_right eb (by omega)
                  have h2 : (j / eb) * eb + eb = (j / eb + 1) * eb := by rw [Nat.succ_mul]
                  omega
                · omega
              have h1 : (x + 1) * eb ≤ (j / eb) * eb := Nat.mul_le_mul_right eb (by omega)
              have h2 : x * eb + eb = (x + 1) * eb := by rw [Nat.succ_mul]
              omega
            rw [bv128_mask_getLsbD he64 (show 8 * j + b - x * (8 * eb) < 128 by omega)]
            simp [show ¬ (8 * j + b - x * (8 * eb) < 8 * eb) by omega]
        have hterm' : (decide (8 * j + b < 128) && !decide (8 * j + b < x * (8 * eb)) &&
            (elem.getLsbD (8 * j + b - x * (8 * eb)) &&
             ((1#128 <<< (8 * eb)) - 1#128).getLsbD (8 * j + b - x * (8 * eb)))) = false := by
          simpa [Bool.and_assoc] using hterm
        rw [hterm']
        simp only [Bool.or_false, show j / eb ≠ x from fun h => hst h.symm, false_or]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [hfold_bit _ 0#128 b hb]
  simp only [BitVec.getLsbD_zero, Bool.false_or, Nat.sub_zero, List.mem_range', hnum,
    Nat.zero_add, Nat.one_mul, exists_eq_right]
  have hmem_iff : j / eb < (if q then 16 else 8) / eb ↔ j < (if q then 16 else 8) := by
    cases q <;> rcases heb with rfl | rfl | rfl | rfl <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  by_cases hjt : j < (if q then 16 else 8)
  · simp [hjt, hmem_iff.mpr hjt, hb]
  · simp [hjt, show ¬ (j / eb < (if q then 16 else 8) / eb) from fun h => hjt (hmem_iff.mp h)]

private theorem extractByte_insLane (old elem : BitVec 128) {eb dstIdx j : Nat}
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbound : dstIdx * eb + eb ≤ 16) (hj : j < 16) :
    let esize := 8 * eb
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    let clearMask := ~~~(mask <<< (dstIdx * esize))
    let res := (old &&& clearMask) ||| ((elem &&& mask) <<< (dstIdx * esize))
    res.extractLsb' (8 * j) 8 =
    if dstIdx * eb ≤ j && j < dstIdx * eb + eb then
      elem.extractLsb' (8 * (j - dstIdx * eb)) 8
    else old.extractLsb' (8 * j) 8 := by
  have he64 : 8 * eb ≤ 64 := by rcases heb with rfl | rfl | rfl | rfl <;> omega
  have hmul : dstIdx * (8 * eb) = 8 * (dstIdx * eb) := by rw [Nat.mul_left_comm]
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
  · simp only [hin.1, hin.2, decide_true, Bool.and_self, ↓reduceIte,
      BitVec.getLsbD_extractLsb', hb, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    have h8 : 8 * j + b < 128 := by omega
    have hge : ¬ (8 * j + b < dstIdx * (8 * eb)) := by omega
    have hsub : 8 * j + b - dstIdx * (8 * eb) = 8 * (j - dstIdx * eb) + b := by omega
    have hlt_e : 8 * (j - dstIdx * eb) + b < 8 * eb := by omega
    simp only [h8, hge, decide_true, decide_false, Bool.true_and, Bool.not_false, hsub,
      bv128_mask_getLsbD he64 (show 8 * (j - dstIdx * eb) + b < 128 by omega),
      hlt_e, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]
  · have hbf : (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false := by
      cases h1 : decide (dstIdx * eb ≤ j)
      · rfl
      · cases h2 : decide (j < dstIdx * eb + eb)
        · rfl
        · exfalso; exact hin ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true,
      Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    have h8 : 8 * j + b < 128 := by omega
    by_cases hlt_lo : 8 * j + b < dstIdx * (8 * eb)
    · simp [h8, hlt_lo]
    · have hge_e : ¬ (8 * j + b - dstIdx * (8 * eb) < 8 * eb) := by omega
      simp [h8, hlt_lo, bv128_mask_getLsbD he64 (show 8 * j + b - dstIdx * (8 * eb) < 128 by omega), hge_e]

private theorem extractByte_ext128 (vm vn : BitVec 128) {idx j : Nat}
    (hidx : idx < 16) (hj : j < 16) :
    (((vm ++ vn : BitVec 256) >>> (idx * 8)).truncate 128).extractLsb' (8 * j) 8 =
    if j + idx < 16 then vn.extractLsb' (8 * (j + idx)) 8
    else vm.extractLsb' (8 * (j + idx - 16)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hlt : j + idx < 16
  · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + b < 128 by omega,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    have h1 : idx * 8 + (8 * j + b) < 128 := by omega
    simp only [h1, ↓reduceIte]
    exact congrArg vn.getLsbD (by omega)
  · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + b < 128 by omega,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    have h1 : ¬ (idx * 8 + (8 * j + b) < 128) := by omega
    simp only [h1, ↓reduceIte]
    exact congrArg vm.getLsbD (by omega)

private theorem extractByte_ext64 (vm vn : BitVec 128) {idx j : Nat}
    (hidx : idx < 8) (hj : j < 16) :
    (((((vm.truncate 64 ++ vn.truncate 64 : BitVec 128) >>> (idx * 8)).truncate 64)).zeroExtend 128).extractLsb' (8 * j) 8 =
    if j < 8 then
      if j + idx < 8 then vn.extractLsb' (8 * (j + idx)) 8
      else vm.extractLsb' (8 * (j + idx - 8)) 8
    else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hj8 : j < 8
  · by_cases hlt : j + idx < 8
    · simp only [hj8, hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        show 8 * j + b < 128 by omega, show 8 * j + b < 64 by omega,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
      have h1 : idx * 8 + (8 * j + b) < 64 := by omega
      simp only [h1, decide_true, ↓reduceIte, Bool.true_and]
      exact congrArg vn.getLsbD (by omega)
    · simp only [hj8, hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        show 8 * j + b < 128 by omega, show 8 * j + b < 64 by omega,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
      have h1 : ¬ (idx * 8 + (8 * j + b) < 64) := by omega
      have h2 : idx * 8 + (8 * j + b) - 64 < 64 := by omega
      simp only [h1, h2, decide_true, ↓reduceIte, Bool.true_and]
      exact congrArg vm.getLsbD (by omega)
  · simp only [hj8, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
      show 8 * j + b < 128 by omega, show ¬ (8 * j + b < 64) by omega,
      decide_false, Bool.false_and, BitVec.getLsbD_zero]

/-! ## 3. Soundness of the Five Non-Memory Partial SIMD/FP Helpers -/

theorem fastExecFmovGprVecPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : BitVec 5}
    (h : fastExecFmovGprVecPartial sf ftype rmode opcode rn rd ps = some ps') :
    ps'.Agrees ρ (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s) ∧
    s.mem.KeepsFrozen (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecFmovGprVecPartial at h
  dsimp only [execInstPure]
  by_cases h1 : (opcode == 0b110#3) = true
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases ha : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
      have hvt := vregTag_byteTag_agrees (hag.vregs rn)
      have htag : RegTag.Agrees ρ ps.mmaps.length
          ((ps.fs.readVReg32 rn).zeroExtend 64) ((s.readVReg32 rn).zeroExtend 64)
          (regTagOfFn fun i => if i < 4 then (ps.getVRegTag rn).byteTag i else .conc) := by
        apply regTagOfFn_agrees; intro j hj
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte]
          have h1e : ∀ v : BitVec 128, ((v.truncate 32).zeroExtend 64).extractLsb' (8 * j) 8 =
              v.extractLsb' (8 * j) 8 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
              BitVec.getLsbD_setWidth, hb, show 8 * j + b < 64 by omega, show 8 * j + b < 32 by omega]
          unfold FastState.readVReg32 CpuState.readVReg32
          rw [h1e, h1e]; exact hvt j (by omega)
        · simp only [hj4, ↓reduceIte, ByteTag.Agrees]
          have h0e : ∀ v : BitVec 128, ((v.truncate 32).zeroExtend 64).extractLsb' (8 * j) 8 = 0#8 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
              BitVec.getLsbD_setWidth, hb, show ¬ (8 * j + b < 32) by omega]
          unfold FastState.readVReg32 CpuState.readVReg32; rw [h0e, h0e]
      refine ⟨agrees_writeReg32_advancePC_tag hag (Reg.fromZRBits rd) htag
          (fun hsp => absurd hsp (regFromZRBits_ne_sp rd)), ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg32_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg32_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg32_mem]))
    · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hb : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
        have hvt := vregTag_byteTag_agrees (hag.vregs rn)
        have htag : RegTag.Agrees ρ ps.mmaps.length (ps.fs.readVReg64 rn) (s.readVReg64 rn)
            (RegTag.ofByteTag8 (ps.getVRegTag rn).lo8) := by
          apply regTag_ofByteTag8_agrees; intro j hj
          have h1e : ∀ v : BitVec 128, (v.truncate 64).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro b hb8
            simp [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb8, show 8 * j + b < 64 by omega]
          unfold FastState.readVReg64 CpuState.readVReg64; rw [h1e, h1e]
          have hj' := hvt j (by omega)
          unfold VRegTag.byteTag at hj'; simp only [hj, ↓reduceIte] at hj'; exact hj'
        refine ⟨agrees_writeReg64_advancePC_tag hag (Reg.fromZRBits rd) htag
            (fun hsp => absurd hsp (regFromZRBits_ne_sp rd)), ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hc : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
          have hvt := vregTag_byteTag_agrees (hag.vregs rn)
          have htag : RegTag.Agrees ρ ps.mmaps.length
              ((ps.fs.readVReg128 rn).extractLsb' 64 64) ((s.readVReg128 rn).extractLsb' 64 64)
              (RegTag.ofByteTag8 (ps.getVRegTag rn).hi8) := by
            apply regTag_ofByteTag8_agrees; intro j hj
            have h1e : ∀ v : BitVec 128, (v.extractLsb' 64 64).extractLsb' (8 * j) 8 =
                v.extractLsb' (8 * (j + 8)) 8 := fun v => by
              apply BitVec.eq_of_getLsbD_eq; intro b hb8
              simp only [BitVec.getLsbD_extractLsb', hb8, show 8 * j + b < 64 by omega, decide_true, Bool.true_and]
              congr 1; omega
            rw [h1e, h1e]
            have hj' := hvt (j + 8) (by omega)
            unfold VRegTag.byteTag at hj'
            simp only [show ¬ (j + 8 < 8) by omega, ↓reduceIte, show j + 8 - 8 = j by omega] at hj'
            exact hj'
          refine ⟨agrees_writeReg64_advancePC_tag hag (Reg.fromZRBits rd) htag
              (fun hsp => absurd hsp (regFromZRBits_ne_sp rd)), ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : (opcode == 0b111#3) = true
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases ha : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
        have hrb := regTag_toByteTag8_agrees (readReg64_agrees hag (Reg.fromZRBits rn))
        have hvtag : VRegTag.Agrees ρ ps.mmaps.length
            ((ps.fs.readReg32 (Reg.fromZRBits rn)).zeroExtend 128)
            ((s.readReg32 (Reg.fromZRBits rn)).zeroExtend 128)
            (VRegTag.ofByteTag8s
              ⟨(ps.getGprTag (Reg.fromZRBits rn)).toByteTag8.b0,
               (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8.b1,
               (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8.b2,
               (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8.b3,
               .conc, .conc, .conc, .conc⟩ ByteTag8.allConc) := by
          apply vregTag_ofByteTag8s_agrees
          · intro j hj
            have h1e : ∀ v : BitVec 64, ((v.truncate 32).zeroExtend 128).extractLsb' (8 * j) 8 =
                if j < 4 then v.extractLsb' (8 * j) 8 else 0#8 := fun v => by
              apply BitVec.eq_of_getLsbD_eq; intro b hb8
              by_cases hj4 : j < 4
              · simp [hj4, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
                  BitVec.getLsbD_setWidth, hb8, show 8 * j + b < 32 by omega, show 8 * j + b < 128 by omega]
              · simp [hj4, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
                  BitVec.getLsbD_setWidth, hb8, show ¬ (8 * j + b < 32) by omega]
            unfold FastState.readReg32 CpuState.readReg32; rw [h1e, h1e]
            match j, hj with
            | 0, _ => exact hrb 0 (by omega)
            | 1, _ => exact hrb 1 (by omega)
            | 2, _ => exact hrb 2 (by omega)
            | 3, _ => exact hrb 3 (by omega)
            | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          · intro j hj
            have h0e : ∀ v : BitVec 64, ((v.truncate 32).zeroExtend 128).extractLsb' (8 * (j + 8)) 8 = 0#8 := fun v => by
              apply BitVec.eq_of_getLsbD_eq; intro b hb8
              simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
                BitVec.getLsbD_setWidth, hb8, show ¬ (8 * (j + 8) + b < 32) by omega]
            unfold FastState.readReg32 CpuState.readReg32; rw [h0e, h0e]
            match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        refine ⟨agrees_writeVReg32_advancePC_tag hag rd hvtag,
          keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg32_mem]))⟩
      · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hb : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
          have hrb := regTag_toByteTag8_agrees (readReg64_agrees hag (Reg.fromZRBits rn))
          have hvtag : VRegTag.Agrees ρ ps.mmaps.length
              ((ps.fs.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)
              ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)
              (VRegTag.ofByteTag8s (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8 ByteTag8.allConc) := by
            apply vregTag_ofByteTag8s_agrees
            · intro j hj
              have h1e : ∀ v : BitVec 64, (v.zeroExtend 128).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8 := fun v => by
                apply BitVec.eq_of_getLsbD_eq; intro b hb8
                simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb8,
                  show 8 * j + b < 64 by omega, show 8 * j + b < 128 by omega]
              rw [h1e, h1e]; exact hrb j hj
            · intro j hj
              have h0e : ∀ v : BitVec 64, (v.zeroExtend 128).extractLsb' (8 * (j + 8)) 8 = 0#8 := fun v => by
                apply BitVec.eq_of_getLsbD_eq; intro b hb8
                simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb8,
                  decide_true, Bool.true_and, show 8 * (j + 8) + b < 128 by omega, BitVec.getLsbD_zero]
                exact bv_getLsbD_ge v (by omega)
              rw [h0e, h0e]
              match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          refine ⟨agrees_writeVReg64_advancePC_tag hag rd hvtag,
            keepsFrozen_refl _, guardedPreserved_refl _ _,
            guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg64_mem]))⟩
        · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hc : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
            have hrb := regTag_toByteTag8_agrees (readReg64_agrees hag (Reg.fromZRBits rn))
            have hvd := vregTag_byteTag_agrees (hag.vregs rd)
            have hvtag : VRegTag.Agrees ρ ps.mmaps.length
                (ps.fs.readReg64 (Reg.fromZRBits rn) ++ (ps.fs.readVReg128 rd).truncate 64)
                (s.readReg64 (Reg.fromZRBits rn) ++ (s.readVReg128 rd).truncate 64)
                (VRegTag.ofByteTag8s (ps.getVRegTag rd).lo8 (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8) := by
              apply vregTag_ofByteTag8s_agrees
              · intro j hj
                have h1e : ∀ (hi : BitVec 64) (v : BitVec 128),
                    (hi ++ v.truncate 64).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8 := fun hi v => by
                  apply BitVec.eq_of_getLsbD_eq; intro b hb8
                  simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
                    BitVec.getLsbD_append, show 8 * j + b < 64 by omega, ↓reduceIte,
                    BitVec.truncate, BitVec.getLsbD_setWidth]
                rw [h1e, h1e]
                have hj' := hvd j (by omega)
                unfold VRegTag.byteTag at hj'; simp only [hj, ↓reduceIte] at hj'; exact hj'
              · intro j hj
                have h1e : ∀ (hi : BitVec 64) (v : BitVec 128),
                    (hi ++ v.truncate 64).extractLsb' (8 * (j + 8)) 8 = hi.extractLsb' (8 * j) 8 := fun hi v => by
                  apply BitVec.eq_of_getLsbD_eq; intro b hb8
                  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb8, decide_true, Bool.true_and,
                    show ¬ (8 * (j + 8) + b < 64) by omega, decide_false, ↓reduceIte]
                  congr 1; omega
                rw [h1e, h1e]; exact hrb j hj
            refine ⟨agrees_writeVReg128_advancePC_tag hag rd hvtag,
              keepsFrozen_refl _, guardedPreserved_refl _ _,
              guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h3 : (opcode == 0b000#3 || opcode == 0b001#3 ||
          (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3))) = true
      · simp only [h3, ↓reduceIte] at h
        by_cases hc : vregTagLowBytesConc (ps.getVRegTag rn) (if ftype == 0b00#2 then 4 else 8) = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hfast : fastExecFmovGprVec sf ftype rmode opcode rn rd ps.fs with
          | none => rw [hfast] at h; nomatch h
          | some fs' =>
            rw [hfast] at h; injection h with h; subst h
            have hgs := fastExecFmovGprVec_sound (fastStateToState_agrees ps.fs) hfast
            dsimp only [execInstPure] at hgs
            simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hgs
            have hr32 : (fastStateToState ps.fs).readVReg32 rn = s.readVReg32 rn := by
              by_cases hft : (ftype == 0b00#2) = true
              · simp only [hft, ↓reduceIte] at hc; exact readVReg32_eq_of_low4 hag hc
              · simp only [Bool.eq_false_iff.mpr hft, Bool.false_eq_true, ↓reduceIte] at hc
                exact bv128_truncate_eq_of_low_bytes (n := 4) (by omega)
                  (fun j hj => vregTagLowBytesConc_eq (hag.vregs rn) (by omega) hc j (by omega))
            by_cases h3a : (opcode == 0b000#3 || opcode == 0b001#3) = true
            · simp only [h3a, ↓reduceIte] at hgs ⊢
              by_cases hft0 : (ftype == 0b00#2) = true
              · simp only [hft0, ↓reduceIte] at hc
                cases sf <;> simp only [hft0, Bool.not_false, Bool.not_true, Bool.and_self,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hgs ⊢ <;>
                  (rw [hr32] at hgs; exact partial_of_ghost_writeReg_orFpsr_conc hag hgm (regFromZRBits_ne_sp rd) hgs)
              · simp only [Bool.eq_false_iff.mpr hft0, Bool.false_eq_true, ↓reduceIte] at hc
                have hr64 : (fastStateToState ps.fs).readVReg64 rn = s.readVReg64 rn :=
                  readVReg64_eq_of_low8 hag hc
                by_cases hft1 : (ftype == 0b01#2) = true
                · cases sf <;> simp only [Bool.eq_false_iff.mpr hft0, hft1, Bool.not_false, Bool.not_true,
                      Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hgs ⊢ <;>
                    (rw [hr64] at hgs; exact partial_of_ghost_writeReg_orFpsr_conc hag hgm (regFromZRBits_ne_sp rd) hgs)
                · unfold fastExecFmovGprVec at hfast
                  simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3a,
                    Bool.eq_false_iff.mpr hft0, Bool.eq_false_iff.mpr hft1,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
            · have h3b : (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)) = true := by
                cases h0' : (opcode == 0b000#3) <;> cases h1' : (opcode == 0b001#3) <;> simp_all
              simp only [Bool.eq_false_iff.mpr h3a, h3b, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              by_cases hft0 : (ftype == 0b00#2) = true
              · cases sf <;> simp only [hft0, Bool.not_false, Bool.not_true, Bool.and_self,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hgs ⊢ <;>
                  (rw [hr32] at hgs; exact partial_of_ghost_writeReg_orFpsr_conc hag hgm (regFromZRBits_ne_sp rd) hgs)
              · simp only [Bool.eq_false_iff.mpr hft0, Bool.false_eq_true, ↓reduceIte] at hc
                have hr64 : (fastStateToState ps.fs).readVReg64 rn = s.readVReg64 rn :=
                  readVReg64_eq_of_low8 hag hc
                by_cases hft1 : (ftype == 0b01#2) = true
                · cases sf <;> simp only [Bool.eq_false_iff.mpr hft0, hft1, Bool.not_false, Bool.not_true,
                      Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hgs ⊢ <;>
                    (rw [hr64] at hgs; exact partial_of_ghost_writeReg_orFpsr_conc hag hgm (regFromZRBits_ne_sp rd) hgs)
                · unfold fastExecFmovGprVec at hfast
                  simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2,
                    Bool.eq_false_iff.mpr h3a, h3b, Bool.eq_false_iff.mpr hft0,
                    Bool.eq_false_iff.mpr hft1, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hfast
                  nomatch hfast
        · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : (rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3)) = true
        · simp only [h4, ↓reduceIte] at h
          by_cases hc : regTagLowBytesConc (ps.getGprTag (Reg.fromZRBits rn)) (if sf then 8 else 4) = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hfast : fastExecFmovGprVec sf ftype rmode opcode rn rd ps.fs with
            | none => rw [hfast] at h; nomatch h
            | some fs' =>
              rw [hfast] at h; injection h with h; subst h
              have hgs := fastExecFmovGprVec_sound (fastStateToState_agrees ps.fs) hfast
              dsimp only [execInstPure] at hgs
              have h3aF : (opcode == 0b000#3 || opcode == 0b001#3) = false := by
                cases h0' : (opcode == 0b000#3) <;> cases h1' : (opcode == 0b001#3) <;> simp_all
              have h3bF : (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)) = false := by
                cases h0' : (opcode == 0b000#3) <;> cases h1' : (opcode == 0b001#3) <;> simp_all
              simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3aF, h3bF, h4,
                Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              cases sf with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hc
                have hr32 : (fastStateToState ps.fs).readReg32 (Reg.fromZRBits rn) = s.readReg32 (Reg.fromZRBits rn) := by
                  have h1 := readReg32_eq_of_low4 hag hc
                  simpa [FastState.readReg32, CpuState.readReg32, fastStateToState,
                    FastState.readReg64_eq (fastStateToState_agrees ps.fs)] using h1
                by_cases hft0 : (ftype == 0b00#2) = true
                · simp only [hft0, Bool.not_false, Bool.and_self, ↓reduceIte] at hgs ⊢
                  rw [hr32] at hgs; exact partial_of_ghost_writeVReg128_orFpsr_conc hag hgm hgs
                · by_cases hft1 : (ftype == 0b01#2) = true
                  · simp only [Bool.eq_false_iff.mpr hft0, hft1, Bool.not_false, Bool.and_self,
                      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                    rw [hr32] at hgs; exact partial_of_ghost_writeVReg128_orFpsr_conc hag hgm hgs
                  · unfold fastExecFmovGprVec at hfast
                    simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3aF, h3bF, h4,
                      Bool.eq_false_iff.mpr hft0, Bool.eq_false_iff.mpr hft1, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
              | true =>
                simp only [↓reduceIte] at hc
                have hr64 : (fastStateToState ps.fs).readReg64 (Reg.fromZRBits rn) = s.readReg64 (Reg.fromZRBits rn) := by
                  have h1 := bv64_eq_of_bytes_eq (regTagLowBytesConc_eq (readReg64_agrees hag (Reg.fromZRBits rn)) (by omega) hc)
                  rw [← FastState.readReg64_eq (fastStateToState_agrees ps.fs)]; exact h1
                by_cases hft0 : (ftype == 0b00#2) = true
                · simp only [hft0, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                  rw [hr64] at hgs; exact partial_of_ghost_writeVReg128_orFpsr_conc hag hgm hgs
                · by_cases hft1 : (ftype == 0b01#2) = true
                  · simp only [Bool.eq_false_iff.mpr hft0, hft1, Bool.not_true, Bool.false_and,
                      Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                    rw [hr64] at hgs; exact partial_of_ghost_writeVReg128_orFpsr_conc hag hgm hgs
                  · unfold fastExecFmovGprVec at hfast
                    simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3aF, h3bF, h4,
                      Bool.eq_false_iff.mpr hft0, Bool.eq_false_iff.mpr hft1, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
          · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at h; nomatch h

theorem fastExecSimdInsDupPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (h : fastExecSimdInsDupPartial q op imm5 imm4 rn rd ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdInsDupPartial at h
  dsimp only [execInstPure]
  by_cases h0 : ((imm5.extractLsb' 0 4) == 0#4) = true
  · simp only [h0, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    set esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    set eb : Nat := esize / 8
    set dstIdx : Nat :=
      if esize == 8 then imm5.toNat >>> 1
      else if esize == 16 then imm5.toNat >>> 2
      else if esize == 32 then imm5.toNat >>> 3
      else imm5.toNat >>> 4
    have hes_props : (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧ esize = 8 * eb ∧ dstIdx * eb + eb ≤ 16 := by
      have himm5 := imm5.isLt
      have h1 : imm5.toNat >>> 1 = imm5.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1
      have h2 : imm5.toNat >>> 2 = imm5.toNat / 4 := Nat.shiftRight_eq_div_pow _ 2
      have h3 : imm5.toNat >>> 3 = imm5.toNat / 8 := Nat.shiftRight_eq_div_pow _ 3
      have h4 : imm5.toNat >>> 4 = imm5.toNat / 16 := Nat.shiftRight_eq_div_pow _ 4
      dsimp only [esize, eb, dstIdx]
      split
      · exact ⟨Or.inl rfl, rfl, by simp only [show (8 == 8) = true from rfl, ↓reduceIte, h1]; omega⟩
      · split
        · exact ⟨Or.inr (Or.inl rfl), rfl, by simp only [show (16 == 8) = false from rfl, show (16 == 16) = true from rfl, Bool.false_eq_true, ↓reduceIte, h2]; omega⟩
        · split
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, by simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl, show (32 == 32) = true from rfl, Bool.false_eq_true, ↓reduceIte, h3]; omega⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl, by simp only [show (64 == 8) = false from rfl, show (64 == 16) = false from rfl, show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte, h4]; omega⟩
    obtain ⟨heb, hes_eq, hdstB⟩ := hes_props
    have hes_eq' : (if (imm5.extractLsb' 0 1) == 1#1 then 8
        else if (imm5.extractLsb' 0 2) == 2#2 then 16
        else if (imm5.extractLsb' 0 3) == 4#3 then 32 else 64) = 8 * eb := hes_eq
    by_cases ha : (!op && imm4 == 0b0001#4 && !(esize == 64 && !q)) = true
    · simp only [ha, ↓reduceIte] at h ⊢
      cases hfast : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        have hgs := fastExecSimdInsDup_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs
        have ha' := ha; dsimp only [esize] at ha'
        simp only [Bool.eq_false_iff.mpr h0, ha', Bool.false_eq_true, ↓reduceIte] at hgs
        apply partial_of_ghost_writeVReg128_tag hag hgm hgs
        have hq : ¬ (eb = 8 ∧ q = false) := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq] at ha
          rintro ⟨h8, rfl⟩; simp [hes_eq, h8] at ha
        apply vregTagOfFn_agrees; intro j hj
        rw [hes_eq', hes_eq, extractByte_mapSimdLanes_const q _ heb hq hj,
            extractByte_mapSimdLanes_const q _ heb hq hj]
        by_cases hjt : j < (if q then 16 else 8)
        · simp only [hjt, ↓reduceIte]
          have hpos : 0 < eb := by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega
          have hmod_lt : j % eb < eb := Nat.mod_lt j hpos
          have h1e : ∀ v : BitVec 64,
              ((v.zeroExtend 128) &&& ((1#128 <<< (8 * eb)) - 1#128)).extractLsb' (8 * (j % eb)) 8 =
              v.extractLsb' (8 * (j % eb)) 8 := fun v => by
            have hlt8 : j % eb < 8 := by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega
            have htr : ((v.zeroExtend 128) &&& ((1#128 <<< (8 * eb)) - 1#128)) =
                getSimdLane (v.zeroExtend 128) (8 * eb) 0 := by
              unfold getSimdLane; simp
            rw [htr, extractByte_getSimdLane (v.zeroExtend 128) heb (by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega) (by omega)]
            simp only [hmod_lt, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
            apply BitVec.eq_of_getLsbD_eq; intro b hb8
            simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb8,
              show 8 * (j % eb) + b < 64 by omega, show 8 * (j % eb) + b < 128 by omega]
          rw [h1e, h1e, ← FastState.readReg64_eq (fastStateToState_agrees ps.fs)]
          exact regTag_toByteTag8_agrees (readReg64_agrees hag (Reg.fromZRBits rn)) (j % eb) (by
            rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega)
        · simp [hjt, ByteTag.Agrees]
    · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have haF : (!op && imm4 == 0b0001#4 && !(esize == 64 && !q)) = false := Bool.eq_false_iff.mpr ha
      dsimp only [esize] at haF
      by_cases hb : (!op && imm4 == 0b0000#4 && !(esize == 64 && !q)) = true
      · simp only [hb, ↓reduceIte] at h ⊢
        cases hfast : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
        | none => rw [hfast] at h; nomatch h
        | some fs' =>
          rw [hfast] at h; injection h with h; subst h
          have hgs := fastExecSimdInsDup_sound (fastStateToState_agrees ps.fs) hfast
          dsimp only [execInstPure] at hgs
          have hb' := hb; dsimp only [esize] at hb'
          simp only [Bool.eq_false_iff.mpr h0, haF, hb', Bool.false_eq_true, ↓reduceIte] at hgs
          apply partial_of_ghost_writeVReg128_tag hag hgm hgs
          have hq : ¬ (eb = 8 ∧ q = false) := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq] at hb
            rintro ⟨h8, rfl⟩; simp [hes_eq, h8] at hb
          apply vregTagOfFn_agrees; intro j hj
          rw [hes_eq', hes_eq, extractByte_mapSimdLanes_const q _ heb hq hj,
              extractByte_mapSimdLanes_const q _ heb hq hj]
          by_cases hjt : j < (if q then 16 else 8)
          · simp only [hjt, ↓reduceIte]
            have hpos : 0 < eb := by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega
            have hmod_lt : j % eb < eb := Nat.mod_lt j hpos
            have hdst_eq : (if 8 * eb == 8 then imm5.toNat >>> 1
                else if 8 * eb == 16 then imm5.toNat >>> 2
                else if 8 * eb == 32 then imm5.toNat >>> 3
                else imm5.toNat >>> 4) = dstIdx := by dsimp only [dstIdx]; rw [hes_eq]
            rw [hdst_eq, extractByte_getSimdLane _ heb hdstB (by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega),
                extractByte_getSimdLane _ heb hdstB (by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega)]
            simp only [hmod_lt, ↓reduceIte]
            exact vregTag_byteTag_agrees (hag.vregs rn) (dstIdx * eb + j % eb) (by omega)
          · simp [hjt, ByteTag.Agrees]
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hbF : (!op && imm4 == 0b0000#4 && !(esize == 64 && !q)) = false := Bool.eq_false_iff.mpr hb
        dsimp only [esize] at hbF
        by_cases hc : (q && !op && imm4 == 0b0011#4) = true
        · simp only [hc, ↓reduceIte] at h ⊢
          cases hfast : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
          | none => rw [hfast] at h; nomatch h
          | some fs' =>
            rw [hfast] at h; injection h with h; subst h
            have hgs := fastExecSimdInsDup_sound (fastStateToState_agrees ps.fs) hfast
            dsimp only [execInstPure] at hgs
            simp only [Bool.eq_false_iff.mpr h0, haF, hbF,
              hc, Bool.false_eq_true, ↓reduceIte] at hgs
            apply partial_of_ghost_writeVReg128_tag hag hgm hgs
            apply vregTagOfFn_agrees; intro j hj
            have hdst_eq : (if 8 * eb == 8 then imm5.toNat >>> 1
                else if 8 * eb == 16 then imm5.toNat >>> 2
                else if 8 * eb == 32 then imm5.toNat >>> 3
                else imm5.toNat >>> 4) = dstIdx := by dsimp only [dstIdx]; rw [hes_eq]
            rw [hes_eq', hes_eq, hdst_eq, extractByte_insLane _ _ heb hdstB hj, extractByte_insLane _ _ heb hdstB hj]
            by_cases hin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
            · simp only [hin.1, hin.2, decide_true, Bool.and_self, ↓reduceIte]
              have hlt8 : j - dstIdx * eb < 8 := by rcases heb with h_eb | h_eb | h_eb | h_eb <;> omega
              have h1e : ∀ v : BitVec 64, (v.zeroExtend 128).extractLsb' (8 * (j - dstIdx * eb)) 8 =
                  v.extractLsb' (8 * (j - dstIdx * eb)) 8 := fun v => by
                apply BitVec.eq_of_getLsbD_eq; intro b hb8
                simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb8,
                  show 8 * (j - dstIdx * eb) + b < 64 by omega, show 8 * (j - dstIdx * eb) + b < 128 by omega]
              rw [h1e, h1e, ← FastState.readReg64_eq (fastStateToState_agrees ps.fs)]
              exact regTag_toByteTag8_agrees (readReg64_agrees hag (Reg.fromZRBits rn)) _ hlt8
            · simp only [show (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false by
                  cases h1 : decide (dstIdx * eb ≤ j) <;> cases h2 : decide (j < dstIdx * eb + eb)
                  · rfl
                  · rfl
                  · rfl
                  · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hin,
                Bool.false_eq_true, ↓reduceIte]
              exact vregTag_byteTag_agrees (hag.vregs rd) j hj
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hd : (!op && imm4 == 0b0111#4 &&
              ((q && esize == 64) || (!q && decide (esize < 64)))) = true
          · simp only [hd, ↓reduceIte] at h ⊢
            cases hfast : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
            | none => rw [hfast] at h; nomatch h
            | some fs' =>
              rw [hfast] at h; injection h with h; subst h
              unfold fastExecSimdInsDup at hfast
              have hd' := hd; dsimp only [esize] at hd'
              simp only [Bool.eq_false_iff.mpr h0, haF, hbF,
                Bool.eq_false_iff.mpr hc, hd', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfast
              subst hfast
              have htag : RegTag.Agrees ρ ps.mmaps.length
                  (match (if q then RegWidth.W64 else RegWidth.W32) with
                    | .W32 => (((getSimdLane (ps.fs.readVReg128 rn) esize dstIdx).truncate 64).truncate 32).zeroExtend 64
                    | .W64 => (getSimdLane (ps.fs.readVReg128 rn) esize dstIdx).truncate 64)
                  (match (if q then RegWidth.W64 else RegWidth.W32) with
                    | .W32 => (((getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64).truncate 32).zeroExtend 64
                    | .W64 => (getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64)
                  (regTagOfFn fun i => if i < eb then (ps.getVRegTag rn).byteTag (dstIdx * eb + i) else .conc) := by
                apply regTagOfFn_agrees; intro j hj
                have hbyte : ∀ v : BitVec 128,
                    (match (if q then RegWidth.W64 else RegWidth.W32) with
                      | .W32 => (((getSimdLane v esize dstIdx).truncate 64).truncate 32).zeroExtend 64
                      | .W64 => (getSimdLane v esize dstIdx).truncate 64).extractLsb' (8 * j) 8 =
                    if j < eb then v.extractLsb' (8 * (dstIdx * eb + j)) 8 else 0#8 := fun v => by
                  have hqeb : (q = true ∧ eb = 8) ∨ (q = false ∧ eb ≤ 4) := by
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
                    cases q <;> rcases heb with h_eb | h_eb | h_eb | h_eb <;>
                      (rw [h_eb] at hes_eq; simp_all [hes_eq])
                  have htr : (match (if q then RegWidth.W64 else RegWidth.W32) with
                      | .W32 => (((getSimdLane v esize dstIdx).truncate 64).truncate 32).zeroExtend 64
                      | .W64 => (getSimdLane v esize dstIdx).truncate 64).extractLsb' (8 * j) 8 =
                      if j < eb then (getSimdLane v (8 * eb) dstIdx).extractLsb' (8 * j) 8 else 0#8 := by
                    rw [← hes_eq]
                    rcases hqeb with ⟨rfl, heb8⟩ | ⟨rfl, heb4⟩
                    · simp only [↓reduceIte, show j < eb by omega]
                      apply BitVec.eq_of_getLsbD_eq; intro b hb8
                      simp [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth, hb8,
                        show 8 * j + b < 64 by omega]
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      by_cases hje : j < eb
                      · simp only [hje, ↓reduceIte]
                        apply BitVec.eq_of_getLsbD_eq; intro b hb8
                        simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.truncate,
                          BitVec.getLsbD_setWidth, hb8, show 8 * j + b < 64 by omega, show 8 * j + b < 32 by omega]
                      · simp only [hje, ↓reduceIte]
                        have hgl := extractByte_getSimdLane v heb hdstB (by omega : j < 16)
                        simp only [hje, ↓reduceIte] at hgl
                        apply BitVec.eq_of_getLsbD_eq; intro b hb8
                        by_cases hj4 : j < 4
                        · have hb0 := congrArg (fun x : BitVec 8 => x.getLsbD b) hgl
                          simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
                            BitVec.getLsbD_zero] at hb0
                          simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
                            BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                            show 8 * j + b < 64 by omega, show 8 * j + b < 32 by omega, BitVec.getLsbD_zero]
                          rw [hes_eq]; exact hb0
                        · simp [BitVec.getLsbD_extractLsb', hb8, BitVec.zeroExtend, BitVec.truncate,
                            BitVec.getLsbD_setWidth, show ¬ (8 * j + b < 32) by omega]
                  rw [htr, extractByte_getSimdLane v heb hdstB (by omega)]
                  by_cases hje : j < eb <;> simp [hje]
                rw [hbyte, hbyte]
                by_cases hje : j < eb
                · simp only [hje, ↓reduceIte]
                  exact vregTag_byteTag_agrees (hag.vregs rn) (dstIdx * eb + j) (by omega)
                · simp [hje, ByteTag.Agrees]
              refine ⟨agrees_writeReg_advancePC_tag hag (if q then .W64 else .W32)
                  (Reg.fromZRBits rd) htag (fun hsp => absurd hsp (regFromZRBits_ne_sp rd)), ?_, ?_, ?_⟩
              · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
              · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
              · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
          · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hdF : (!op && imm4 == 0b0111#4 &&
                ((q && esize == 64) || (!q && decide (esize < 64)))) = false := Bool.eq_false_iff.mpr hd
            dsimp only [esize] at hdF
            by_cases he : (!op && imm4 == 0b0101#4 &&
                ((q && decide (esize < 64)) || (!q && decide (esize < 32)))) = true
            · simp only [he, ↓reduceIte] at h ⊢
              have hlc_sound : ∀ (rem start : Nat),
                  fastExecSimdInsDupPartial.laneConc (ps.getVRegTag rn) start rem = true →
                  ∀ j, start ≤ j → j < start + rem → (ps.getVRegTag rn).byteTag j = .conc := by
                intro rem
                induction rem with
                | zero => intro _ _ _ _ _; omega
                | succ r ih =>
                  intro start hrec j hge hlt
                  unfold fastExecSimdInsDupPartial.laneConc at hrec
                  simp only [Bool.and_eq_true, beq_iff_eq] at hrec
                  by_cases hj : j = start
                  · subst hj; exact hrec.1
                  · exact ih (start + 1) hrec.2 j (by omega) (by omega)
              by_cases hlc : fastExecSimdInsDupPartial.laneConc (ps.getVRegTag rn) (dstIdx * eb) eb = true
              · simp only [hlc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hfast : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
                | none => rw [hfast] at h; nomatch h
                | some fs' =>
                  rw [hfast] at h; injection h with h; subst h
                  unfold fastExecSimdInsDup at hfast
                  have he' := he; dsimp only [esize] at he'
                  simp only [Bool.eq_false_iff.mpr h0, haF, hbF,
                    Bool.eq_false_iff.mpr hc, hdF, he', Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq] at hfast
                  subst hfast
                  have hlane_eq : getSimdLane (ps.fs.readVReg128 rn) esize dstIdx =
                      getSimdLane (s.readVReg128 rn) esize dstIdx := by
                    apply bv128_eq_of_bytes_eq; intro j hj
                    rw [hes_eq, extractByte_getSimdLane _ heb hdstB hj, extractByte_getSimdLane _ heb hdstB hj]
                    by_cases hje : j < eb
                    · simp only [hje, ↓reduceIte]
                      have hba := vregTag_byteTag_agrees (hag.vregs rn) (dstIdx * eb + j) (by omega)
                      rw [hlc_sound eb (dstIdx * eb) hlc (dstIdx * eb + j) (by omega) (by omega)] at hba
                      exact hba.symm
                    · simp [hje]
                  rw [hlane_eq]
                  refine ⟨agrees_writeReg_advancePC_conc hag (if q then .W64 else .W32) (Reg.fromZRBits rd) _,
                    ?_, ?_, ?_⟩
                  · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
                  · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
                  · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
              · simp only [Bool.eq_false_iff.mpr hlc, Bool.not_false, ↓reduceIte] at h; nomatch h
            · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at h ⊢
              have heF : (!op && imm4 == 0b0101#4 &&
                  ((q && decide (esize < 64)) || (!q && decide (esize < 32)))) = false := Bool.eq_false_iff.mpr he
              dsimp only [esize] at heF
              by_cases hf : (q && op) = true
              · simp only [hf, ↓reduceIte] at h ⊢
                cases hfast : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
                | none => rw [hfast] at h; nomatch h
                | some fs' =>
                  rw [hfast] at h; injection h with h; subst h
                  have hgs := fastExecSimdInsDup_sound (fastStateToState_agrees ps.fs) hfast
                  dsimp only [execInstPure] at hgs
                  simp only [Bool.eq_false_iff.mpr h0, haF, hbF,
                    Bool.eq_false_iff.mpr hc, hdF, heF, hf,
                    Bool.false_eq_true, ↓reduceIte] at hgs
                  set srcIdx : Nat :=
                    if esize == 8 then imm4.toNat
                    else if esize == 16 then imm4.toNat >>> 1
                    else if esize == 32 then imm4.toNat >>> 2
                    else imm4.toNat >>> 3
                  have hsrcB : srcIdx * eb + eb ≤ 16 := by
                    have himm4 := imm4.isLt
                    have h1 : imm4.toNat >>> 1 = imm4.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1
                    have h2 : imm4.toNat >>> 2 = imm4.toNat / 4 := Nat.shiftRight_eq_div_pow _ 2
                    have h3 : imm4.toNat >>> 3 = imm4.toNat / 8 := Nat.shiftRight_eq_div_pow _ 3
                    dsimp only [srcIdx]
                    rcases heb with h_eb | h_eb | h_eb | h_eb <;>
                      (rw [hes_eq, h_eb]; simp [h1, h2, h3]; omega)
                  have hget_mask : ∀ v : BitVec 128,
                      getSimdLane v esize srcIdx &&& ((1#128 <<< esize) - 1#128) =
                      getSimdLane v esize srcIdx := fun v => by
                    unfold getSimdLane; rw [BitVec.and_assoc, BitVec.and_self]
                  apply partial_of_ghost_writeVReg128_tag hag hgm hgs
                  apply vregTagOfFn_agrees; intro j hj
                  have hdst_eq : (if 8 * eb == 8 then imm5.toNat >>> 1
                      else if 8 * eb == 16 then imm5.toNat >>> 2
                      else if 8 * eb == 32 then imm5.toNat >>> 3
                      else imm5.toNat >>> 4) = dstIdx := by dsimp only [dstIdx]; rw [hes_eq]
                  have hget_mask' : ∀ v : BitVec 128,
                      getSimdLane v (8 * eb) srcIdx &&& ((1#128 <<< (8 * eb)) - 1#128) =
                      getSimdLane v (8 * eb) srcIdx := fun v => by rw [← hes_eq]; exact hget_mask v
                  rw [hes_eq', hes_eq, hdst_eq,
                      ← hget_mask' ((fastStateToState ps.fs).readVReg128 rn),
                      ← hget_mask' (s.readVReg128 rn),
                      extractByte_insLane _ _ heb hdstB hj, extractByte_insLane _ _ heb hdstB hj]
                  by_cases hin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
                  · simp only [hin.1, hin.2, decide_true, Bool.and_self, ↓reduceIte]
                    rw [extractByte_getSimdLane _ heb hsrcB (by omega),
                        extractByte_getSimdLane _ heb hsrcB (by omega)]
                    simp only [show j - dstIdx * eb < eb by omega, ↓reduceIte]
                    exact vregTag_byteTag_agrees (hag.vregs rn) (srcIdx * eb + (j - dstIdx * eb)) (by omega)
                  · simp only [show (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false by
                        cases h1 : decide (dstIdx * eb ≤ j) <;> cases h2 : decide (j < dstIdx * eb + eb)
                        · rfl
                        · rfl
                        · rfl
                        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hin,
                      Bool.false_eq_true, ↓reduceIte]
                    exact vregTag_byteTag_agrees (hag.vregs rd) j hj
              · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at h; nomatch h

theorem fastExecSimdThreeSamePartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {q u : Bool} {size : BitVec 2} {rm opcode rn rd : BitVec 5}
    (h : fastExecSimdThreeSamePartial q u size rm opcode rn rd ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdThreeSame q u size rm opcode rn rd) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdThreeSamePartial at h
  by_cases hmov : ((opcode == 0b00011#5 && !u) && size == 0b10#2 && rn == rm) = true
  · simp only [hmov, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmov
    obtain ⟨⟨⟨hop, hu⟩, hsz⟩, hrm⟩ := hmov
    subst hop; subst hu; subst hsz; subst hrm
    dsimp only [execInstPure]
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.or_self]
    cases q with
    | true =>
      simp only [↓reduceIte]
      refine ⟨agrees_writeVReg128_advancePC_tag hag rd (hag.vregs rn),
        keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hvt : VRegTag.Agrees ρ ps.mmaps.length
          (((ps.fs.readVReg128 rn).truncate 64).zeroExtend 128)
          (((s.readVReg128 rn).truncate 64).zeroExtend 128)
          (VRegTag.ofByteTag8s (ps.getVRegTag rn).lo8 ByteTag8.allConc) := by
        have hb := vregTag_byteTag_agrees (hag.vregs rn)
        apply vregTag_ofByteTag8s_agrees
        · intro j hj
          have h1e : ∀ v : BitVec 128, ((v.truncate 64).zeroExtend 128).extractLsb' (8 * j) 8 =
              v.extractLsb' (8 * j) 8 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro b hb8
            simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
              hb8, show 8 * j + b < 64 by omega, show 8 * j + b < 128 by omega]
          rw [h1e, h1e]
          have hj' := hb j (by omega)
          unfold VRegTag.byteTag at hj'; simp only [hj, ↓reduceIte] at hj'; exact hj'
        · intro j hj
          have h0e : ∀ v : BitVec 128, ((v.truncate 64).zeroExtend 128).extractLsb' (8 * (j + 8)) 8 = 0#8 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro b hb8
            simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
              hb8, show ¬ (8 * (j + 8) + b < 64) by omega]
          rw [h0e, h0e]
          match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      refine ⟨agrees_writeVReg128_advancePC_tag hag rd hvt,
        keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
  · simp only [Bool.eq_false_iff.mpr hmov, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hzero : ((opcode == 0b00011#5 && rn == rm) &&
        ((u && size == 0b00#2) || (!u && size == 0b01#2))) = true
    · simp only [hzero, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hzero
      obtain ⟨⟨hop, hrm⟩, hcase⟩ := hzero
      subst hop; subst hrm
      dsimp only [execInstPure]; simp only [beq_self_eq_true, ↓reduceIte]
      have h0tr1 : (if q then (0#128 : BitVec 128) else ((0#128 : BitVec 128).truncate 64).zeroExtend 128) = 0#128 := by
        cases q <;> rfl
      have h0tr2 : (if q then (0 : BitVec 128) else ((0 : BitVec 128).truncate 64).zeroExtend 128) = 0#128 := by
        cases q <;> rfl
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [BitVec.xor_self, h0tr1, h0tr2]
        refine ⟨agrees_writeVReg128_advancePC_conc hag rd 0#128,
          keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
      · simp only [BitVec.and_not_self, h0tr1, h0tr2]
        refine ⟨agrees_writeVReg128_advancePC_conc hag rd 0#128,
          keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hzero, Bool.false_eq_true, ↓reduceIte] at h
      set needB := if q then 16 else 8
      set readsRd : Bool :=
        if opcode == 0b00011#5 then u && size != 0b00#2
        else if size == 0b11#2 && !q then true
        else if opcode == 0b10000#5 || opcode == 0b10001#5 || opcode == 0b00111#5 ||
            opcode == 0b00110#5 || opcode == 0b01000#5 || (!u && opcode == 0b10111#5) then false
        else true
      by_cases hconc : (vregTagLowBytesConc (ps.getVRegTag rn) needB &&
          vregTagLowBytesConc (ps.getVRegTag rm) needB &&
          (!readsRd || vregTagLowBytesConc (ps.getVRegTag rd) 16)) = true
      · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hfast : fastExecSimdThreeSame q u size rm opcode rn rd ps.fs with
        | none => rw [hfast] at h; nomatch h
        | some fs' =>
          rw [hfast] at h; injection h with h; subst h
          simp only [Bool.and_eq_true] at hconc
          obtain ⟨⟨hcn, hcm⟩, hcd⟩ := hconc
          have hgs := fastExecSimdThreeSame_sound (fastStateToState_agrees ps.fs) hfast
          have hrd_eq : readsRd = true → (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd := fun hr => by
            simp only [hr, Bool.not_true, Bool.false_or] at hcd
            exact bv128_eq_of_bytes_eq (vregTagLowBytesConc_eq (hag.vregs rd) (Nat.le_refl _) hcd)
          dsimp only [execInstPure] at hgs ⊢
          have htruncQ_eq : ∀ a b : BitVec 128,
              (if q then a else (a.truncate 64).zeroExtend 128) =
              (if q then b else (b.truncate 64).zeroExtend 128) ↔
              (if q then a = b else a.truncate 64 = b.truncate 64) := fun a b => by
            cases q with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro heq
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                have h1 := congrArg (fun x : BitVec 128 => x.getLsbD k) heq
                simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, show k < 128 by omega] using h1
              · intro heq; rw [heq]
          have hvn_eq : if q then (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn
              else ((fastStateToState ps.fs).readVReg128 rn).truncate 64 = (s.readVReg128 rn).truncate 64 := by
            cases q with
            | true =>
              simp only [↓reduceIte] at hcn ⊢
              exact bv128_eq_of_bytes_eq (vregTagLowBytesConc_eq (hag.vregs rn) (Nat.le_refl _) hcn)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcn ⊢
              exact readVReg64_eq_of_low8 hag hcn
          have hvm_eq : if q then (fastStateToState ps.fs).readVReg128 rm = s.readVReg128 rm
              else ((fastStateToState ps.fs).readVReg128 rm).truncate 64 = (s.readVReg128 rm).truncate 64 := by
            cases q with
            | true =>
              simp only [↓reduceIte] at hcm ⊢
              exact bv128_eq_of_bytes_eq (vregTagLowBytesConc_eq (hag.vregs rm) (Nat.le_refl _) hcm)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcm ⊢
              exact readVReg64_eq_of_low8 hag hcm
          have hzip_eq : ∀ (f : BitVec 128 → BitVec 128 → BitVec 128),
              zipSimdLanes q (8 <<< size.toNat) ((fastStateToState ps.fs).readVReg128 rn)
                ((fastStateToState ps.fs).readVReg128 rm) f =
              zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm) f := by
            intro f
            cases q with
            | true =>
              simp only [↓reduceIte] at hvn_eq hvm_eq
              rw [hvn_eq, hvm_eq]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hvn_eq hvm_eq
              exact zipSimdLanes_false_eq_of_truncate64 hvn_eq hvm_eq (bv2_esize_cases size) f
          have hext_eq : readsRd = true →
              evalSimdThreeSameExt q u size opcode ((fastStateToState ps.fs).readVReg128 rd)
                ((fastStateToState ps.fs).readVReg128 rn) ((fastStateToState ps.fs).readVReg128 rm) =
              evalSimdThreeSameExt q u size opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) ∧
              evalSimdThreeSameExtSatFlags q u size opcode
                ((fastStateToState ps.fs).readVReg128 rn) ((fastStateToState ps.fs).readVReg128 rm) =
              evalSimdThreeSameExtSatFlags q u size opcode (s.readVReg128 rn) (s.readVReg128 rm) := by
            intro hrr
            rw [hrd_eq hrr]
            cases q with
            | true =>
              simp only [↓reduceIte] at hvn_eq hvm_eq; rw [hvn_eq, hvm_eq]; exact ⟨rfl, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hvn_eq hvm_eq
              exact ⟨evalSimdThreeSameExt_false_eq_of_truncate64 u size opcode _ hvn_eq hvm_eq,
                     evalSimdThreeSameExtSatFlags_false_eq_of_truncate64 u size opcode hvn_eq hvm_eq⟩
          by_cases h1 : (opcode == 0b00011#5) = true
          · simp only [h1, ↓reduceIte] at hgs ⊢
            cases u with
            | false =>
              match hsz : size with
              | 0b00#2 =>
                have hval : (if q then (fastStateToState ps.fs).readVReg128 rn &&& (fastStateToState ps.fs).readVReg128 rm
                    else (((fastStateToState ps.fs).readVReg128 rn &&& (fastStateToState ps.fs).readVReg128 rm).truncate 64).zeroExtend 128) =
                    (if q then s.readVReg128 rn &&& s.readVReg128 rm
                    else ((s.readVReg128 rn &&& s.readVReg128 rm).truncate 64).zeroExtend 128) := by
                  rw [htruncQ_eq]; cases q <;> simp_all [bv128_trunc64_and]
                rw [hval] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              | 0b01#2 =>
                have hval : (if q then (fastStateToState ps.fs).readVReg128 rn &&& ~~~(fastStateToState ps.fs).readVReg128 rm
                    else (((fastStateToState ps.fs).readVReg128 rn &&& ~~~(fastStateToState ps.fs).readVReg128 rm).truncate 64).zeroExtend 128) =
                    (if q then s.readVReg128 rn &&& ~~~s.readVReg128 rm
                    else ((s.readVReg128 rn &&& ~~~s.readVReg128 rm).truncate 64).zeroExtend 128) := by
                  rw [htruncQ_eq]; cases q <;> simp_all [bv128_trunc64_and, bv128_trunc64_not]
                rw [hval] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              | 0b10#2 =>
                have hval : (if q then (fastStateToState ps.fs).readVReg128 rn ||| (fastStateToState ps.fs).readVReg128 rm
                    else (((fastStateToState ps.fs).readVReg128 rn ||| (fastStateToState ps.fs).readVReg128 rm).truncate 64).zeroExtend 128) =
                    (if q then s.readVReg128 rn ||| s.readVReg128 rm
                    else ((s.readVReg128 rn ||| s.readVReg128 rm).truncate 64).zeroExtend 128) := by
                  rw [htruncQ_eq]; cases q <;> simp_all [bv128_trunc64_or]
                rw [hval] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              | 0b11#2 =>
                have hval : (if q then (fastStateToState ps.fs).readVReg128 rn ||| ~~~(fastStateToState ps.fs).readVReg128 rm
                    else (((fastStateToState ps.fs).readVReg128 rn ||| ~~~(fastStateToState ps.fs).readVReg128 rm).truncate 64).zeroExtend 128) =
                    (if q then s.readVReg128 rn ||| ~~~s.readVReg128 rm
                    else ((s.readVReg128 rn ||| ~~~s.readVReg128 rm).truncate 64).zeroExtend 128) := by
                  rw [htruncQ_eq]; cases q <;> simp_all [bv128_trunc64_or, bv128_trunc64_not]
                rw [hval] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
            | true =>
              match hsz : size with
              | 0b00#2 =>
                have hval : (if q then (fastStateToState ps.fs).readVReg128 rn ^^^ (fastStateToState ps.fs).readVReg128 rm
                    else (((fastStateToState ps.fs).readVReg128 rn ^^^ (fastStateToState ps.fs).readVReg128 rm).truncate 64).zeroExtend 128) =
                    (if q then s.readVReg128 rn ^^^ s.readVReg128 rm
                    else ((s.readVReg128 rn ^^^ s.readVReg128 rm).truncate 64).zeroExtend 128) := by
                  rw [htruncQ_eq]; cases q <;> simp_all [bv128_trunc64_xor]
                rw [hval] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              | 0b01#2 =>
                have hrr : readsRd = true := by dsimp only [readsRd]; rw [hsz]; simp [h1]
                have hrde := hrd_eq hrr
                have hval : (if q then (((fastStateToState ps.fs).readVReg128 rn ^^^ (fastStateToState ps.fs).readVReg128 rm) &&& (fastStateToState ps.fs).readVReg128 rd) ^^^ (fastStateToState ps.fs).readVReg128 rm
                    else (((((fastStateToState ps.fs).readVReg128 rn ^^^ (fastStateToState ps.fs).readVReg128 rm) &&& (fastStateToState ps.fs).readVReg128 rd) ^^^ (fastStateToState ps.fs).readVReg128 rm).truncate 64).zeroExtend 128) =
                    (if q then ((s.readVReg128 rn ^^^ s.readVReg128 rm) &&& s.readVReg128 rd) ^^^ s.readVReg128 rm
                    else ((((s.readVReg128 rn ^^^ s.readVReg128 rm) &&& s.readVReg128 rd) ^^^ s.readVReg128 rm).truncate 64).zeroExtend 128) := by
                  rw [htruncQ_eq, hrde]; cases q <;> simp_all [bv128_trunc64_xor, bv128_trunc64_and]
                rw [hval] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              | 0b10#2 =>
                have hrr : readsRd = true := by dsimp only [readsRd]; rw [hsz]; simp [h1]
                obtain ⟨he1, he2⟩ := hext_eq hrr
                rw [he1, he2] at hgs
                exact partial_of_ghost_applySimdSatResult hag hgm (hrd_eq hrr) hgs
              | 0b11#2 =>
                have hrr : readsRd = true := by dsimp only [readsRd]; rw [hsz]; simp [h1]
                obtain ⟨he1, he2⟩ := hext_eq hrr
                rw [he1, he2] at hgs
                exact partial_of_ghost_applySimdSatResult hag hgm (hrd_eq hrr) hgs
          · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            by_cases h2 : (size == 0b11#2 && !q) = true
            · simp only [h2, ↓reduceIte] at hgs ⊢
              have hrr : readsRd = true := by dsimp only [readsRd]; simp [Bool.eq_false_iff.mpr h1, h2]
              obtain ⟨he1, he2⟩ := hext_eq hrr
              rw [he1, he2] at hgs
              exact partial_of_ghost_applySimdSatResult hag hgm (hrd_eq hrr) hgs
            · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              by_cases h3 : (opcode == 0b10000#5) = true
              · simp only [h3, ↓reduceIte] at hgs ⊢
                rw [hzip_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                by_cases h4 : (opcode == 0b10001#5) = true
                · simp only [h4, ↓reduceIte] at hgs ⊢
                  rw [hzip_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                  by_cases h5 : (opcode == 0b00111#5) = true
                  · simp only [h5, ↓reduceIte] at hgs ⊢
                    rw [hzip_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                  · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                    by_cases h6 : (opcode == 0b00110#5) = true
                    · simp only [h6, ↓reduceIte] at hgs ⊢
                      rw [hzip_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                    · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                      by_cases h7 : (opcode == 0b01000#5) = true
                      · simp only [h7, ↓reduceIte] at hgs ⊢
                        rw [hzip_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                      · simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                        by_cases h8 : (!u && opcode == 0b10111#5) = true
                        · simp only [h8, ↓reduceIte] at hgs ⊢
                          change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
                            (forIn (m := Id) [0:(if q then 128 else 64) / (8 <<< size.toNat)] 0#128 fun i acc =>
                              pure (ForInStep.yield (acc |||
                                ((getSimdLane (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then (fastStateToState ps.fs).readVReg128 rn else (fastStateToState ps.fs).readVReg128 rm)
                                    (8 <<< size.toNat) (2 * if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then i else i - (if q then 128 else 64) / (8 <<< size.toNat) / 2) +
                                  getSimdLane (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then (fastStateToState ps.fs).readVReg128 rn else (fastStateToState ps.fs).readVReg128 rm)
                                    (8 <<< size.toNat) (2 * (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then i else i - (if q then 128 else 64) / (8 <<< size.toNat) / 2) + 1)) &&&
                                  ((1#128 <<< (8 <<< size.toNat)) - 1#128)) <<< (i * (8 <<< size.toNat))))).run).advancePC at hgs
                          have hpair_eq :
                              (forIn (m := Id) [0:(if q then 128 else 64) / (8 <<< size.toNat)] 0#128 fun i acc =>
                                pure (ForInStep.yield (acc |||
                                  ((getSimdLane (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then (fastStateToState ps.fs).readVReg128 rn else (fastStateToState ps.fs).readVReg128 rm)
                                      (8 <<< size.toNat) (2 * if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then i else i - (if q then 128 else 64) / (8 <<< size.toNat) / 2) +
                                    getSimdLane (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then (fastStateToState ps.fs).readVReg128 rn else (fastStateToState ps.fs).readVReg128 rm)
                                      (8 <<< size.toNat) (2 * (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then i else i - (if q then 128 else 64) / (8 <<< size.toNat) / 2) + 1)) &&&
                                    ((1#128 <<< (8 <<< size.toNat)) - 1#128)) <<< (i * (8 <<< size.toNat))))).run =
                              (forIn (m := Id) [0:(if q then 128 else 64) / (8 <<< size.toNat)] 0#128 fun i acc =>
                                pure (ForInStep.yield (acc |||
                                  ((getSimdLane (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then s.readVReg128 rn else s.readVReg128 rm)
                                      (8 <<< size.toNat) (2 * if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then i else i - (if q then 128 else 64) / (8 <<< size.toNat) / 2) +
                                    getSimdLane (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then s.readVReg128 rn else s.readVReg128 rm)
                                      (8 <<< size.toNat) (2 * (if i < (if q then 128 else 64) / (8 <<< size.toNat) / 2 then i else i - (if q then 128 else 64) / (8 <<< size.toNat) / 2) + 1)) &&&
                                    ((1#128 <<< (8 <<< size.toNat)) - 1#128)) <<< (i * (8 <<< size.toNat))))).run := by
                            cases q with
                            | true =>
                              simp only [↓reduceIte] at hvn_eq hvm_eq ⊢
                              rw [hvn_eq, hvm_eq]
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hvn_eq hvm_eq ⊢
                              have hne3 : size.toNat ≠ 3 := by
                                have h2F := Bool.eq_false_iff.mpr h2
                                simp only [Bool.not_false, Bool.and_true, beq_eq_false_iff_ne] at h2F
                                intro h3s; exact h2F (BitVec.eq_of_toNat_eq h3s)
                              have hsz : size = 0b00#2 ∨ size = 0b01#2 ∨ size = 0b10#2 := by
                                have hlt2 : size.toNat < 4 := size.isLt
                                by_cases h0' : size.toNat = 0
                                · exact Or.inl (BitVec.eq_of_toNat_eq h0')
                                · by_cases h1' : size.toNat = 1
                                  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1'))
                                  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (show size.toNat = 2 by omega)))
                              rw [← fastRangeLoop_eq_forIn, ← fastRangeLoop_eq_forIn]
                              apply fastRangeLoop_congr; intro k _ hlt acc
                              have h2j0 : (2 * (if k < 64 / (8 <<< size.toNat) / 2 then k else k - 64 / (8 <<< size.toNat) / 2) + 1) * (8 <<< size.toNat) ≤ 64 := by
                                rcases hsz with rfl | rfl | rfl <;>
                                  (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                                    show 8 <<< (0b10#2).toNat = 32 from rfl] at hlt ⊢; split <;> omega)
                              have h2j1 : (2 * (if k < 64 / (8 <<< size.toNat) / 2 then k else k - 64 / (8 <<< size.toNat) / 2) + 1 + 1) * (8 <<< size.toNat) ≤ 64 := by
                                rcases hsz with rfl | rfl | rfl <;>
                                  (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                                    show 8 <<< (0b10#2).toNat = 32 from rfl] at hlt ⊢; split <;> omega)
                              have hsrc_tr : (if k < 64 / (8 <<< size.toNat) / 2 then (fastStateToState ps.fs).readVReg128 rn else (fastStateToState ps.fs).readVReg128 rm).truncate 64 =
                                  (if k < 64 / (8 <<< size.toNat) / 2 then s.readVReg128 rn else s.readVReg128 rm).truncate 64 := by
                                split <;> assumption
                              rw [getSimdLane_eq_of_truncate64 hsrc_tr h2j0,
                                  getSimdLane_eq_of_truncate64 hsrc_tr h2j1]
                          rw [hpair_eq] at hgs
                          exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                        · simp only [Bool.eq_false_iff.mpr h8, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                          have hrr : readsRd = true := by
                            dsimp only [readsRd]
                            simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2,
                              Bool.eq_false_iff.mpr h3, Bool.eq_false_iff.mpr h4,
                              Bool.eq_false_iff.mpr h5, Bool.eq_false_iff.mpr h6,
                              Bool.eq_false_iff.mpr h7, Bool.eq_false_iff.mpr h8]
                          obtain ⟨he1, he2⟩ := hext_eq hrr
                          rw [he1, he2] at hgs
                          exact partial_of_ghost_applySimdSatResult hag hgm (hrd_eq hrr) hgs
      · simp only [Bool.eq_false_iff.mpr hconc, Bool.not_false, ↓reduceIte] at h; nomatch h

theorem fastExecSimdExtPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {q : Bool} {rm : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (h : fastExecSimdExtPartial q rm imm4 rn rd ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdExt q rm imm4 rn rd) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdExt q rm imm4 rn rd) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.simdExt q rm imm4 rn rd) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdExtPartial at h
  by_cases hbad : (!q && imm4.getLsbD 3) = true
  · simp only [hbad, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases hfast : fastExecSimdExt q rm imm4 rn rd ps.fs with
    | none => rw [hfast] at h; nomatch h
    | some fs' =>
      rw [hfast] at h; injection h with h; subst h
      have hgs := fastExecSimdExt_sound (fastStateToState_agrees ps.fs) hfast
      dsimp only [execInstPure] at hgs ⊢
      simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
      cases q with
      | true =>
        simp only [↓reduceIte] at hgs ⊢
        apply partial_of_ghost_writeVReg128_tag hag hgm hgs
        apply vregTagOfFn_agrees; intro j hj
        rw [extractByte_ext128 _ _ imm4.isLt hj, extractByte_ext128 _ _ imm4.isLt hj]
        by_cases hlt : j + imm4.toNat < 16
        · simp only [hlt, ↓reduceIte]
          exact vregTag_byteTag_agrees (hag.vregs rn) (j + imm4.toNat) hlt
        · simp only [hlt, ↓reduceIte]
          exact vregTag_byteTag_agrees (hag.vregs rm) (j + imm4.toNat - 16) (by have := imm4.isLt; omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hgs ⊢
        have hlt8 : imm4.toNat < 8 := by
          have hb3 : imm4.getLsbD 3 = false := by
            have := Bool.eq_false_iff.mpr hbad; simp at this; exact this
          have := imm4.isLt
          simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hb3
          omega
        apply partial_of_ghost_writeVReg128_tag hag hgm hgs
        apply vregTagOfFn_agrees; intro j hj
        rw [extractByte_ext64 _ _ hlt8 hj, extractByte_ext64 _ _ hlt8 hj]
        by_cases hj8 : j < 8
        · simp only [hj8, ↓reduceIte]
          by_cases hlt : j + imm4.toNat < 8
          · simp only [hlt, ↓reduceIte]
            exact vregTag_byteTag_agrees (hag.vregs rn) (j + imm4.toNat) (by omega)
          · simp only [hlt, ↓reduceIte]
            exact vregTag_byteTag_agrees (hag.vregs rm) (j + imm4.toNat - 8) (by omega)
        · simp [hj8, ByteTag.Agrees]

theorem fastExecSimdImmShiftPartial_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {q op : Bool} {immh : BitVec 4} {immb : BitVec 3} {opc rn rd : BitVec 5}
    (h : fastExecSimdImmShiftPartial q op immh immb opc rn rd ps = some ps') :
    ps'.Agrees ρ (execInstPure (.simdImmShift q op immh immb opc rn rd) s) ∧
    s.mem.KeepsFrozen (execInstPure (.simdImmShift q op immh immb opc rn rd) s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure (.simdImmShift q op immh immb opc rn rd) s).mem ∧
    GuardedStaticMapped ps' := by
  unfold fastExecSimdImmShiftPartial at h
  set cmode := opc.extractLsb' 1 4
  set isPureMovi : Bool :=
    immh == 0#4 && !opc.getLsbD 0 &&
    ((!op && cmode == 0b1110#4) || (op && cmode == 0b1110#4) ||
     (!op && (cmode &&& 0b1001#4) == 0b0000#4) || (!op && (cmode &&& 0b1101#4) == 0b1000#4))
  by_cases hpm : isPureMovi = true
  · have hpm' := hpm; dsimp only [isPureMovi] at hpm'
    simp only [hpm', ↓reduceIte] at h
    cases hfast : fastExecSimdImmShift q op immh immb opc rn rd ps.fs with
    | none => rw [hfast] at h; nomatch h
    | some fs' =>
      rw [hfast] at h; injection h with h; subst h
      have hgs := fastExecSimdImmShift_sound (fastStateToState_agrees ps.fs) hfast
      dsimp only [execInstPure] at hgs ⊢
      simp only [isPureMovi, Bool.and_eq_true, Bool.not_eq_true'] at hpm
      obtain ⟨⟨h0, hopc0⟩, hcases⟩ := hpm
      simp only [h0, hopc0, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
      simp only [Bool.or_eq_true] at hcases
      dsimp only [cmode] at hcases
      rcases hcases with ((ha | hb) | hc) | hd
      · simp only [ha, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
      · by_cases ha : (!op && opc.extractLsb' 1 4 == 0b1110#4) = true
        · simp only [ha, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
        · simp only [Bool.eq_false_iff.mpr ha, hb, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
          exact partial_of_ghost_writeVReg128_conc hag hgm hgs
      · by_cases ha : (!op && opc.extractLsb' 1 4 == 0b1110#4) = true
        · simp only [ha, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
        · by_cases hb : (op && opc.extractLsb' 1 4 == 0b1110#4) = true
          · simp only [Bool.eq_false_iff.mpr ha, hb, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            exact partial_of_ghost_writeVReg128_conc hag hgm hgs
          · simp only [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb, hc, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            exact partial_of_ghost_writeVReg128_conc hag hgm hgs
      · by_cases ha : (!op && opc.extractLsb' 1 4 == 0b1110#4) = true
        · simp only [ha, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
        · by_cases hb : (op && opc.extractLsb' 1 4 == 0b1110#4) = true
          · simp only [Bool.eq_false_iff.mpr ha, hb, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            exact partial_of_ghost_writeVReg128_conc hag hgm hgs
          · by_cases hc : (!op && (opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0000#4) = true
            · simp only [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb, hc, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              exact partial_of_ghost_writeVReg128_conc hag hgm hgs
            · simp only [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb, Bool.eq_false_iff.mpr hc, hd,
                Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              exact partial_of_ghost_writeVReg128_conc hag hgm hgs
  · have hpmF' : isPureMovi = false := Bool.eq_false_iff.mpr hpm
    dsimp only [isPureMovi] at hpmF'
    simp only [hpmF', Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0 : (immh == 0#4) = true
    · simp only [h0, ↓reduceIte] at h
      by_cases hcd : (ps.getVRegTag rd != .conc) = true
      · simp only [hcd, ↓reduceIte] at h; nomatch h
      · have hrd : ps.getVRegTag rd = .conc := by
          have := Bool.eq_false_iff.mpr hcd; simp only [bne_eq_false_iff_eq] at this; exact this
        simp only [Bool.eq_false_iff.mpr hcd, Bool.false_eq_true, ↓reduceIte] at h
        cases hfast : fastExecSimdImmShift q op immh immb opc rn rd ps.fs with
        | none => rw [hfast] at h; nomatch h
        | some fs' =>
          rw [hfast] at h; injection h with h; subst h
          have hgs := fastExecSimdImmShift_sound (fastStateToState_agrees ps.fs) hfast
          dsimp only [execInstPure] at hgs ⊢
          have hrd_eq : (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd :=
            readVReg128_eq_of_conc hag hrd
          simp only [h0, ↓reduceIte] at hgs ⊢
          by_cases hopc0 : opc.getLsbD 0 = true
          · simp only [hopc0, ↓reduceIte] at hgs ⊢
            rw [hrd_eq] at hgs; exact partial_of_ghost_applySimdResult hag hgm hrd_eq hgs
          · simp only [Bool.eq_false_iff.mpr hopc0, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            have hpmF := Bool.eq_false_iff.mpr hpm
            simp only [isPureMovi, h0, Bool.eq_false_iff.mpr hopc0, Bool.not_false, Bool.and_self,
              Bool.true_and, Bool.or_eq_false_iff] at hpmF
            dsimp only [cmode] at hpmF
            simp only [hpmF.1.1.1, hpmF.1.1.2, hpmF.1.2, hpmF.2, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            rw [hrd_eq] at hgs; exact partial_of_ghost_applySimdResult hag hgm hrd_eq hgs
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at h
      set readsRd : Bool :=
        !(!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) &&
        !(op && opc == 0b10100#5 && !immh.getLsbD 3) &&
        !(op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q))
      by_cases hconc : (ps.getVRegTag rn == .conc && (!readsRd || ps.getVRegTag rd == .conc)) = true
      · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hfast : fastExecSimdImmShift q op immh immb opc rn rd ps.fs with
        | none => rw [hfast] at h; nomatch h
        | some fs' =>
          rw [hfast] at h; injection h with h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hconc
          obtain ⟨hrn, hcd⟩ := hconc
          have hrn_eq : (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn :=
            readVReg128_eq_of_conc hag hrn
          have hgs := fastExecSimdImmShift_sound (fastStateToState_agrees ps.fs) hfast
          dsimp only [execInstPure] at hgs ⊢
          simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
          by_cases ha : (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true
          · simp only [ha, ↓reduceIte] at hgs ⊢
            rw [hrn_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            by_cases hb : (op && opc == 0b10100#5 && !immh.getLsbD 3) = true
            · simp only [hb, ↓reduceIte] at hgs ⊢
              rw [hrn_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
            · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              by_cases hc : (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) = true
              · simp only [hc, ↓reduceIte] at hgs ⊢
                rw [hrn_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                have hrd : ps.getVRegTag rd = .conc := by
                  have hrr : readsRd = true := by
                    dsimp only [readsRd]
                    rw [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb, Bool.eq_false_iff.mpr hc]; rfl
                  simp only [hrr, Bool.not_true, Bool.false_or, beq_iff_eq] at hcd; exact hcd
                have hrd_eq : (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd :=
                  readVReg128_eq_of_conc hag hrd
                by_cases hd : (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true
                · simp only [hd, ↓reduceIte] at hgs ⊢
                  rw [hrn_eq, hrd_eq] at hgs; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                  rw [hrn_eq, hrd_eq] at hgs; exact partial_of_ghost_applySimdSatResult hag hgm hrd_eq hgs
      · simp only [Bool.eq_false_iff.mpr hconc, Bool.not_false, ↓reduceIte] at h; nomatch h

/-! ## 4. Top-Level `fastEvalInstPartial_pure_sound`, `guardedStatic`, and `Step` Soundness -/

private theorem evalAddSub_flags_spec (w : Width) (op : AddSubOp) (x y : BitVec 64)
    (cin : Option Bool) :
    (op.setsFlags = true → ∃ p, (evalAddSub w op x y cin).2 = some p) ∧
    (op.setsFlags = false → (evalAddSub w op x y cin).2 = none) := by
  cases op <;> cases w <;> simp [evalAddSub, AddSubOp.setsFlags]

private theorem evalLogical_flags_spec (w : Width) (op : LogicalOp) (x y : BitVec 64) (p : PState) :
    ((op == .ANDS || op == .BICS) = true → ∃ q, (evalLogical w op x y p).2 = some q) ∧
    ((op == .ANDS || op == .BICS) = false → (evalLogical w op x y p).2 = none) := by
  cases op <;> cases w <;>
    (unfold evalLogical; constructor <;> intro h <;> first | exact absurd h (by decide) | exact ⟨_, rfl⟩ | rfl)

private theorem addSub_write_step_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {w : Width} {op : AddSubOp} {rd : Reg} {xSh xRe ySh yRe : BitVec 64} {resTag : RegTag}
    (hres : RegTag.Agrees ρ ps.mmaps.length
      (match w with | .W32 => ((evalAddSub w op xSh ySh none).1.truncate 32).zeroExtend 64
                    | .W64 => (evalAddSub w op xSh ySh none).1)
      (match w with | .W32 => ((evalAddSub w op xRe yRe none).1.truncate 32).zeroExtend 64
                    | .W64 => (evalAddSub w op xRe yRe none).1) resTag)
    (hfl : op.setsFlags = true → (evalAddSub w op xSh ySh none).2 = (evalAddSub w op xRe yRe none).2)
    (hck : setGprTagChecked
      { ps with fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op xSh ySh none).1)
                        (evalAddSub w op xSh ySh none).2).advancePC,
                pstatePoison := if op.setsFlags then false else ps.pstatePoison } rd resTag = some ps') :
    ps'.Agrees ρ
      ((match (evalAddSub w op xRe yRe none).2 with
        | some p => (s.writeReg w rd (evalAddSub w op xRe yRe none).1).setPState p
        | none => s.writeReg w rd (evalAddSub w op xRe yRe none).1).advancePC) ∧
    s.mem.KeepsFrozen
      ((match (evalAddSub w op xRe yRe none).2 with
        | some p => (s.writeReg w rd (evalAddSub w op xRe yRe none).1).setPState p
        | none => s.writeReg w rd (evalAddSub w op xRe yRe none).1).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem
      ((match (evalAddSub w op xRe yRe none).2 with
        | some p => (s.writeReg w rd (evalAddSub w op xRe yRe none).1).setPState p
        | none => s.writeReg w rd (evalAddSub w op xRe yRe none).1).advancePC).mem ∧
    GuardedStaticMapped ps' := by
  obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim hck
  have h1 := agrees_writeReg_tag hag w rd hres (fun hr => by
    have hc := hsp hr; rw [hc] at hres; cases w <;> exact hres)
  have hopt_spec := evalAddSub_flags_spec w op xSh ySh none
  have hopt_spec_re := evalAddSub_flags_spec w op xRe yRe none
  have h2 := agrees_applyOptPState_exact h1 (sf := op.setsFlags)
    (optSh := (evalAddSub w op xSh ySh none).2) (optRe := (evalAddSub w op xRe yRe none).2)
    ⟨fun hs => by
        obtain ⟨p, hp⟩ := hopt_spec.1 hs
        exact ⟨p, hp, (hfl hs).symm.trans hp⟩,
     fun hns => ⟨hopt_spec.2 hns, hopt_spec_re.2 hns⟩⟩
  have h3 := agrees_advancePC h2
  let ps1 := { ps with fs := ps.fs.writeReg w rd (evalAddSub w op xSh ySh none).1 }.setGprTag rd resTag
  let ps2 : PartialFastState := {
    ps with
    fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op xSh ySh none).1)
            (evalAddSub w op xSh ySh none).2).advancePC
    pstatePoison := if op.setsFlags then false else ps.pstatePoison }
  have hswap : ({ ps1 with
      fs := (applyOptPState ps1.fs (evalAddSub w op xSh ySh none).2).advancePC,
      pstatePoison := if op.setsFlags then false else ps1.pstatePoison }) =
      ps2.setGprTag rd resTag := by
    obtain ⟨g', hg'⟩ := setGprTag_eq_update { ps with fs := ps.fs.writeReg w rd (evalAddSub w op xSh ySh none).1 } rd resTag
    have hg'' : ps2.setGprTag rd resTag = { ps2 with gprTags := g' } := by
      cases rd with
      | sp | xzr =>
        simp only [PartialFastState.setGprTag] at hg' ⊢
        injection hg' with _ hge; subst hge; rfl
      | gpr idx =>
        unfold PartialFastState.setGprTag at hg' ⊢
        by_cases h31 : (idx == 31#5) = true
        · simp only [h31, ↓reduceIte] at hg' ⊢
          injection hg' with _ hge; subst hge; rfl
        · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte] at hg' ⊢
          cases resTag <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq] at hg' ⊢ <;>
            (injection hg' with _ hge; subst hge; rfl)
    dsimp only [ps1]; rw [hg', hg'']
  change ({ ps1 with
      fs := (applyOptPState ps1.fs (evalAddSub w op xSh ySh none).2).advancePC,
      pstatePoison := if op.setsFlags then false else ps1.pstatePoison }).Agrees ρ _ at h3
  rw [hswap] at h3
  have hmem_s : ((match (evalAddSub w op xRe yRe none).2 with
        | some p => (s.writeReg w rd (evalAddSub w op xRe yRe none).1).setPState p
        | none => s.writeReg w rd (evalAddSub w op xRe yRe none).1).advancePC).mem = s.mem := by
    cases (evalAddSub w op xRe yRe none).2 <;>
      (dsimp only [CpuState.advancePC, CpuState.setPState]; exact cpuState_writeReg_mem s w rd _)
  refine ⟨h3, by rw [hmem_s]; exact keepsFrozen_refl _, by rw [hmem_s]; exact guardedPreserved_refl _ _, ?_⟩
  exact guardedStaticMapped_setGprTag' rd resTag
    (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, applyOptPState_mem, writeReg_mem]))

private theorem logical_write_step_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {w : Width} {op : LogicalOp} {rd : Reg} {xSh xRe ySh yRe : BitVec 64} {resTag : RegTag}
    (hres : RegTag.Agrees ρ ps.mmaps.length
      (match w with | .W32 => ((evalLogical w op xSh ySh ps.fs.pstate).1.truncate 32).zeroExtend 64
                    | .W64 => (evalLogical w op xSh ySh ps.fs.pstate).1)
      (match w with | .W32 => ((evalLogical w op xRe yRe s.pstate).1.truncate 32).zeroExtend 64
                    | .W64 => (evalLogical w op xRe yRe s.pstate).1) resTag)
    (hfl : (op == .ANDS || op == .BICS) = true →
      (evalLogical w op xSh ySh ps.fs.pstate).2 = (evalLogical w op xRe yRe s.pstate).2)
    (hck : setGprTagChecked
      { ps with fs := (applyOptPState (ps.fs.writeReg w rd (evalLogical w op xSh ySh ps.fs.pstate).1)
                        (evalLogical w op xSh ySh ps.fs.pstate).2).advancePC,
                pstatePoison := if (op == .ANDS || op == .BICS) then false else ps.pstatePoison } rd resTag = some ps') :
    ps'.Agrees ρ
      ((match (evalLogical w op xRe yRe s.pstate).2 with
        | some p => (s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).setPState p
        | none => s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).advancePC) ∧
    s.mem.KeepsFrozen
      ((match (evalLogical w op xRe yRe s.pstate).2 with
        | some p => (s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).setPState p
        | none => s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).advancePC).mem ∧
    GuardedPreserved ps.guardedStatic s.mem
      ((match (evalLogical w op xRe yRe s.pstate).2 with
        | some p => (s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).setPState p
        | none => s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).advancePC).mem ∧
    GuardedStaticMapped ps' := by
  obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim hck
  have h1 := agrees_writeReg_tag hag w rd hres (fun hr => by
    have hc := hsp hr; rw [hc] at hres; cases w <;> exact hres)
  have hopt_sh := evalLogical_flags_spec w op xSh ySh ps.fs.pstate
  have hopt_re := evalLogical_flags_spec w op xRe yRe s.pstate
  have h2 := agrees_applyOptPState_exact h1 (sf := (op == .ANDS || op == .BICS))
    (optSh := (evalLogical w op xSh ySh ps.fs.pstate).2)
    (optRe := (evalLogical w op xRe yRe s.pstate).2)
    ⟨fun hs => by
        obtain ⟨p, hp⟩ := hopt_sh.1 hs
        exact ⟨p, hp, (hfl hs).symm.trans hp⟩,
     fun hns => ⟨hopt_sh.2 hns, hopt_re.2 hns⟩⟩
  have h3 := agrees_advancePC h2
  let ps1 := { ps with fs := ps.fs.writeReg w rd (evalLogical w op xSh ySh ps.fs.pstate).1 }.setGprTag rd resTag
  let ps2 : PartialFastState := {
    ps with
    fs := (applyOptPState (ps.fs.writeReg w rd (evalLogical w op xSh ySh ps.fs.pstate).1)
            (evalLogical w op xSh ySh ps.fs.pstate).2).advancePC
    pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps.pstatePoison }
  have hswap : ({ ps1 with
      fs := (applyOptPState ps1.fs (evalLogical w op xSh ySh ps.fs.pstate).2).advancePC,
      pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps1.pstatePoison }) =
      ps2.setGprTag rd resTag := by
    obtain ⟨g', hg'⟩ := setGprTag_eq_update { ps with fs := ps.fs.writeReg w rd (evalLogical w op xSh ySh ps.fs.pstate).1 } rd resTag
    have hg'' : ps2.setGprTag rd resTag = { ps2 with gprTags := g' } := by
      cases rd with
      | sp | xzr =>
        simp only [PartialFastState.setGprTag] at hg' ⊢
        injection hg' with _ hge; subst hge; rfl
      | gpr idx =>
        unfold PartialFastState.setGprTag at hg' ⊢
        by_cases h31 : (idx == 31#5) = true
        · simp only [h31, ↓reduceIte] at hg' ⊢
          injection hg' with _ hge; subst hge; rfl
        · simp only [Bool.eq_false_iff.mpr h31, Bool.false_eq_true, ↓reduceIte] at hg' ⊢
          cases resTag <;> simp only [withForcedBinTree_eq, withForcedNat_eq, withForcedBV_eq] at hg' ⊢ <;>
            (injection hg' with _ hge; subst hge; rfl)
    dsimp only [ps1]; rw [hg', hg'']
  change ({ ps1 with
      fs := (applyOptPState ps1.fs (evalLogical w op xSh ySh ps.fs.pstate).2).advancePC,
      pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps1.pstatePoison }).Agrees ρ _ at h3
  rw [hswap] at h3
  have hmem_s : ((match (evalLogical w op xRe yRe s.pstate).2 with
        | some p => (s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).setPState p
        | none => s.writeReg w rd (evalLogical w op xRe yRe s.pstate).1).advancePC).mem = s.mem := by
    cases (evalLogical w op xRe yRe s.pstate).2 <;>
      (dsimp only [CpuState.advancePC, CpuState.setPState]; exact cpuState_writeReg_mem s w rd _)
  refine ⟨h3, by rw [hmem_s]; exact keepsFrozen_refl _, by rw [hmem_s]; exact guardedPreserved_refl _ _, ?_⟩
  exact guardedStaticMapped_setGprTag' rd resTag
    (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, applyOptPState_mem, writeReg_mem]))

private theorem simd_tblConc_sound (ps : PartialFastState) (rn : BitVec 5) :
    ∀ (rem start : Nat),
      fastEvalInstPartial.tblConc ps rn start rem = true →
      ∀ k, start ≤ k → k < start + rem → ps.getVRegTag (rn + BitVec.ofNat 5 k) = .conc := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; omega
  | succ r ih =>
    intro start hrec k hge hlt
    unfold fastEvalInstPartial.tblConc at hrec
    simp only [Bool.and_eq_true, beq_iff_eq] at hrec
    by_cases hks : k = start
    · subst hks; exact hrec.1
    · exact ih (start + 1) hrec.2 k (by omega) (by omega)

/-- Pure-instruction soundness of `fastEvalInstPartial` for every non-`SVC #0` instruction. -/
theorem fastEvalInstPartial_pure_sound {ρ : Nat → BitVec 64} {ps ps' : PartialFastState}
    {s : State} (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {inst : Arm64.Instr} (hnsvc : inst ≠ .system false 0#16)
    (h : fastEvalInstPartial inst ps = some ps') :
    ps'.Agrees ρ (execInstPure inst s) ∧
    s.mem.KeepsFrozen (execInstPure inst s).mem ∧
    GuardedPreserved ps.guardedStatic s.mem (execInstPure inst s).mem ∧
    GuardedStaticMapped ps' := by
  cases inst with
  | nop | hint _ | prfm _ _ | prfmLit _ _ | barrier _ _ =>
    simp only [fastEvalInstPartial, Option.some.injEq] at h; subst h
    exact ⟨agrees_advancePC hag, keepsFrozen_refl _, guardedPreserved_refl _ _,
      guardedStaticMapped_withFs' hgm (advancePC_mem _)⟩
  | b offset =>
    simp only [fastEvalInstPartial, Option.some.injEq] at h; subst h
    dsimp only [execInstPure]; rw [hag.pc]
    exact ⟨agrees_setPC hag (s.pc + offset), keepsFrozen_refl _, guardedPreserved_refl _ _,
      guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
  | bl offset =>
    simp only [fastEvalInstPartial, Option.some.injEq] at h; subst h
    dsimp only [execInstPure]; rw [hag.pc]
    refine ⟨agrees_writeReg64_setPC_conc hag Reg.lr (s.pc + 4#64) (s.pc + offset), ?_, ?_, ?_⟩
    · dsimp only [CpuState.setPC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
    · dsimp only [CpuState.setPC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
    · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [setPC_mem, writeReg64_mem]))
  | adr page rd offset =>
    simp only [fastEvalInstPartial, Option.some.injEq] at h; subst h
    dsimp only [execInstPure]; rw [hag.pc]
    refine ⟨agrees_writeReg64_advancePC_conc hag rd _, ?_, ?_, ?_⟩
    · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
    · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
    · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
  | bCond cond offset =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    by_cases hal : (cond == .AL || cond == .NV) = true
    · simp only [hal, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨_, h2⟩ := conditionHolds_eq_of_al_nv (p1 := ps.fs.pstate) (p2 := s.pstate) hal
      rw [h2, hag.pc]; simp only [↓reduceIte]
      exact ⟨agrees_setPC hag (s.pc + offset), keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
    · simp only [Bool.eq_false_iff.mpr hal, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hp : ps.pstatePoison = true
      · simp only [hp, ↓reduceIte] at h; nomatch h
      · have hpF := Bool.eq_false_iff.mpr hp
        have hstep : (if ConditionHolds cond ps.fs.pstate then
            some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
            else some { ps with fs := ps.fs.advancePC }) = some ps' := by
          rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h; exact h
        rw [hag.pstate hpF, hag.pc] at hstep
        by_cases hch : ConditionHolds cond s.pstate = true
        · simp only [hch, ↓reduceIte, Option.some.injEq] at hstep ⊢; subst hstep
          exact ⟨agrees_setPC hag (s.pc + offset), keepsFrozen_refl _, guardedPreserved_refl _ _,
            guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
        · simp only [Bool.eq_false_iff.mpr hch, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep ⊢; subst hstep
          exact ⟨agrees_advancePC hag, keepsFrozen_refl _, guardedPreserved_refl _ _,
            guardedStaticMapped_withFs' hgm (advancePC_mem _)⟩
  | br rn =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    by_cases hc : (ps.getGprTag rn != .conc) = true
    · simp only [hc, ↓reduceIte] at h; nomatch h
    · have hc' : ps.getGprTag rn = .conc := by
        have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      rw [readReg64_eq_of_conc hag hc']
      exact ⟨agrees_setPC hag (s.readReg64 rn), keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
  | ret rn =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    by_cases hc : (ps.getGprTag rn != .conc) = true
    · simp only [hc, ↓reduceIte] at h; nomatch h
    · have hc' : ps.getGprTag rn = .conc := by
        have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      rw [readReg64_eq_of_conc hag hc']
      exact ⟨agrees_setPC hag (s.readReg64 rn), keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
  | blr rn =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    by_cases hc : (ps.getGprTag rn != .conc) = true
    · simp only [hc, ↓reduceIte] at h; nomatch h
    · have hc' : ps.getGprTag rn = .conc := by
        have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      rw [readReg64_eq_of_conc hag hc', hag.pc]
      refine ⟨agrees_writeReg64_setPC_conc hag Reg.lr (s.pc + 4#64) (s.readReg64 rn), ?_, ?_, ?_⟩
      · dsimp only [CpuState.setPC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.setPC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [setPC_mem, writeReg64_mem]))
  | cbz w isNonZero rt offset =>
    dsimp only [fastEvalInstPartial] at h; dsimp only [execInstPure]
    have hfinish :
        (if (if isNonZero then (ps.fs.readReg w rt == 0#64) != true else ps.fs.readReg w rt == 0#64) then
          some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
        else some { ps with fs := ps.fs.advancePC }) = some ps' →
        (ps.fs.readReg w rt == 0#64) = (s.readReg w rt == 0#64) →
        ps'.Agrees ρ (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then
            s.setPC (s.pc + offset) else s.advancePC) ∧
        s.mem.KeepsFrozen (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then
            s.setPC (s.pc + offset) else s.advancePC).mem ∧
        GuardedPreserved ps.guardedStatic s.mem
          (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then
            s.setPC (s.pc + offset) else s.advancePC).mem ∧
        GuardedStaticMapped ps' := by
      intro hbr_eq hzero_eq
      rw [hzero_eq, hag.pc] at hbr_eq
      by_cases hbr : (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) = true
      · simp only [hbr, ↓reduceIte, Option.some.injEq] at hbr_eq ⊢; subst hbr_eq
        exact ⟨agrees_setPC hag (s.pc + offset), keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
      · simp only [Bool.eq_false_iff.mpr hbr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbr_eq ⊢; subst hbr_eq
        exact ⟨agrees_advancePC hag, keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (advancePC_mem _)⟩
    by_cases hc : regTagIsConcForWidth w (ps.getGprTag rt) = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h
      exact hfinish h (by rw [readReg_eq_of_concForWidth hag hc])
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      cases w with
      | W32 =>
        cases htg : ps.getGprTag rt <;> (rw [htg] at h; dsimp only at h; nomatch h)
      | W64 =>
        cases htg : ps.getGprTag rt with
        | conc | unknown | bytes _ => rw [htg] at h; dsimp only at h; nomatch h
        | relPtr id off =>
          rw [htg] at h; dsimp only at h
          by_cases hok : relPtrInUserRange off = true
          · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            apply hfinish h
            have hra := readReg64_agrees hag rt; rw [htg] at hra
            rcases hra with ⟨hid, hsh, hre⟩
            obtain ⟨hsh_lo, _, hre_lo, _, _, _⟩ := relPtr_in_safe_interval hag.mem hid hok
            have hne_sh : ps.fs.readReg .W64 rt ≠ 0#64 := fun hz => by
              have : (shadowBaseOfId id + off).toNat = 0 := by rw [← hsh]; exact congrArg BitVec.toNat hz
              unfold MMAP_MIN_ADDR at hsh_lo; omega
            have hne_re : s.readReg .W64 rt ≠ 0#64 := fun hz => by
              have : (ρ id + off).toNat = 0 := by rw [← hre]; exact congrArg BitVec.toNat hz
              unfold MMAP_MIN_ADDR at hre_lo; omega
            rw [beq_false_of_ne hne_sh, beq_false_of_ne hne_re]
          · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at h; nomatch h
  | tbz w isNonZero rt bitPos offset =>
    dsimp only [fastEvalInstPartial] at h; dsimp only [execInstPure]
    let ok : Bool :=
      match ps.getGprTag rt with
      | .conc => true
      | .relPtr _ _ => decide (bitPos < 12)
      | .bytes bs =>
        if decide (bitPos < 64) then
          match bs.get (bitPos / 8) with
          | .conc => true
          | .relByte _ idx _ => decide (bitPos < 12 && idx == bitPos / 8)
          | .unknown => false
        else false
      | .unknown => false
    change (if !ok then none
      else if (ps.fs.readReg64 rt).getLsbD bitPos == isNonZero then
        some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
      else some { ps with fs := ps.fs.advancePC }) = some ps' at h
    by_cases hok : ok = true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hbit_eq : (ps.fs.readReg64 rt).getLsbD bitPos = (s.readReg64 rt).getLsbD bitPos := by
        have hra := readReg64_agrees hag rt
        dsimp only [ok] at hok
        have htag_case : ∀ tag, ps.getGprTag rt = tag →
            (match tag with
              | .conc => true
              | .relPtr _ _ => decide (bitPos < 12)
              | .bytes bs =>
                if decide (bitPos < 64) then
                  match bs.get (bitPos / 8) with
                  | .conc => true
                  | .relByte _ idx _ => decide (bitPos < 12 && idx == bitPos / 8)
                  | .unknown => false
                else false
              | .unknown => false) = true →
            (ps.fs.readReg64 rt).getLsbD bitPos = (s.readReg64 rt).getLsbD bitPos := by
          intro tag htg hok'
          cases tag with
          | conc => rw [readReg64_eq_of_conc hag htg]
          | unknown => nomatch hok'
          | relPtr id off =>
            rw [htg] at hra
            simp only [decide_eq_true_eq] at hok'
            rcases hra with ⟨hid, hsh, hre⟩
            obtain ⟨_, halign, _, hcnt⟩ := mmap_bounds_of_lt hag.mem hid
            obtain ⟨_, _, _, hsh_align⟩ := shadowBaseOfId_props hcnt
            rw [hsh, hre, bv64_add_getLsbD_lt12 hsh_align hok', bv64_add_getLsbD_lt12 halign hok']
          | bytes bs =>
            rw [htg] at hra
            by_cases h64 : bitPos < 64
            · simp only [h64, decide_true, ↓reduceIte] at hok'
              have hja := hra (bitPos / 8) (by omega)
              have hbit_ex : ∀ v : BitVec 64, v.getLsbD bitPos = (v.extractLsb' (8 * (bitPos / 8)) 8).getLsbD (bitPos % 8) := fun v => by
                simp only [BitVec.getLsbD_extractLsb', show bitPos % 8 < 8 by omega, decide_true, Bool.true_and]
                congr 1; omega
              rw [hbit_ex, hbit_ex]
              cases hbt : bs.get (bitPos / 8) with
              | conc => rw [hbt] at hja; rw [hja]
              | unknown => rw [hbt] at hok'; nomatch hok'
              | relByte id idx off =>
                rw [hbt] at hok' hja
                simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hok'
                rcases hok' with ⟨h12, hidx⟩
                rcases hja with ⟨hid, _, hsh, hre⟩
                subst hidx
                obtain ⟨_, halign, _, hcnt⟩ := mmap_bounds_of_lt hag.mem hid
                obtain ⟨_, _, _, hsh_align⟩ := shadowBaseOfId_props hcnt
                rw [hsh, hre]
                simp only [BitVec.getLsbD_extractLsb', show bitPos % 8 < 8 by omega, decide_true, Bool.true_and]
                have hpos : 8 * (bitPos / 8) + bitPos % 8 = bitPos := by omega
                rw [hpos, bv64_add_getLsbD_lt12 hsh_align h12, bv64_add_getLsbD_lt12 halign h12]
            · simp only [show ¬ (bitPos < 64) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hok'
        exact htag_case (ps.getGprTag rt) rfl hok
      rw [hbit_eq, hag.pc] at h
      by_cases hbr : ((s.readReg64 rt).getLsbD bitPos == isNonZero) = true
      · simp only [hbr, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
        exact ⟨agrees_setPC hag (s.pc + offset), keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (setPC_mem _ _)⟩
      · simp only [Bool.eq_false_iff.mpr hbr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
        exact ⟨agrees_advancePC hag, keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (advancePC_mem _)⟩
    · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at h; nomatch h
  | moveWide w op rd imm16 hw =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execMoveWide]
    cases op with
    | MOVK =>
      simp only [show (MoveWideOp.MOVK == MoveWideOp.MOVK) = true from rfl, ↓reduceIte] at h
      by_cases hc : regTagIsConcForWidth w (ps.getGprTag rd) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
        unfold fastExecMoveWide; rw [readReg_eq_of_concForWidth hag hc]
        refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
        cases w with
        | W32 =>
          simp only [show (RegWidth.W32 == RegWidth.W64) = false from rfl, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at h; nomatch h
        | W64 =>
          by_cases hhwB : (hw == 0 || hw == 16 || hw == 32 || hw == 48) = true
          · simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, Bool.true_and, hhwB, ↓reduceIte] at h
            simp only [Bool.or_eq_true, beq_iff_eq] at hhwB
            have hhw' : hw = 0 ∨ hw = 16 ∨ hw = 32 ∨ hw = 48 := by
              rcases hhwB with ((h0 | h16) | h32) | h48
              · exact Or.inl h0
              · exact Or.inr (Or.inl h16)
              · exact Or.inr (Or.inr (Or.inl h32))
              · exact Or.inr (Or.inr (Or.inr h48))
            obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim h
            unfold fastExecMoveWide
            have hba := bv64_movk_byte_agrees (readReg64_agrees hag rd) imm16 hhw'
            dsimp only at hba
            refine ⟨agrees_writeReg_advancePC_tag hag .W64 rd hba (fun hr => by
              have h1 := hsp hr; rw [h1] at hba; exact hba), ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
          · simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, Bool.true_and,
              Bool.eq_false_iff.mpr hhwB, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
    | MOVZ =>
      simp only [show (MoveWideOp.MOVZ == MoveWideOp.MOVK) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at h; subst h
      unfold fastExecMoveWide
      refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
    | MOVN =>
      simp only [show (MoveWideOp.MOVN == MoveWideOp.MOVK) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at h; subst h
      unfold fastExecMoveWide
      refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
  | addSubImm w op rd rn imm12 shift12 =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execAddSubImm]
    set imm : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
    by_cases hc : regTagIsConcForWidth w (ps.getGprTag rn) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      unfold fastExecAddSubImm
      have hxeq := readReg_eq_of_concForWidth hag hc
      have hck : setGprTagChecked { ps with
          fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) imm none).1)
            (evalAddSub w op (ps.fs.readReg w rn) imm none).2).advancePC,
          pstatePoison := if op.setsFlags then false else ps.pstatePoison } rd .conc =
          some ({ ps with
            fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) imm none).1)
              (evalAddSub w op (ps.fs.readReg w rn) imm none).2).advancePC,
            pstatePoison := if op.setsFlags then false else ps.pstatePoison }.setGprTag rd .conc) := by
        simp [setGprTagChecked]
      exact addSub_write_step_sound hag hgm (by rw [hxeq]; cases w <;> rfl) (fun _ => by rw [hxeq]) hck
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmov : (op == .ADD && imm == 0#64) = true
      · have hmov' := hmov; dsimp only [imm] at hmov'
        simp only [hmov', ↓reduceIte] at h
        have hop : op = .ADD := by
          cases op <;> first | rfl | (simp only [Bool.and_eq_true] at hmov; exact absurd hmov.1 (by decide))
        have himm0 : imm = 0#64 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hmov; exact hmov.2
        subst hop
        unfold fastExecAddSubImm at h
        obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim h
        have hadd0 : ∀ v : BitVec 64, (evalAddSub w .ADD v 0#64 none).1 =
            match w with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v := fun v => by
          cases w with
          | W64 => simp [evalAddSub, addWithCarry64_res_eq]
          | W32 =>
            simp only [evalAddSub, AddWithCarry32, Bool.false_eq_true, ↓reduceIte,
              show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl,
              show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl, BitVec.zero_add]
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (v.truncate 32).isLt]
        have hfl0 : ∀ v : BitVec 64, (evalAddSub w .ADD v 0#64 none).2 = none := fun _ => by cases w <;> rfl
        have himm0' : (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) = 0#64 := himm0
        rw [himm0, himm0']
        simp only [hadd0, hfl0, applyOptPState]
        cases w with
        | W64 =>
          have hres := readReg64_agrees hag rn
          refine ⟨agrees_writeReg_advancePC_tag hag .W64 rd hres (fun hr => by
            have hc1 := hsp hr; dsimp only at hc1; rw [hc1] at hres; exact hres), ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
        | W32 =>
          have htr := regTag_trunc32_agrees (readReg64_agrees hag rn)
          have hidem : ∀ v : BitVec 64, (((((v.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
              (v.truncate 32).zeroExtend 64 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
            cases decide (k < 32) <;> rfl
          have hres : RegTag.Agrees ρ ps.mmaps.length
              ((((ps.fs.readReg .W32 rn).truncate 32).zeroExtend 64).truncate 32 |>.zeroExtend 64)
              ((((s.readReg .W32 rn).truncate 32).zeroExtend 64).truncate 32 |>.zeroExtend 64)
              (regTagTrunc32 (ps.getGprTag rn)) := by
            unfold regTagTrunc32
            simpa only [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32,
              hidem] using htr
          refine ⟨agrees_writeReg_advancePC_tag hag .W32 rd hres (fun hr => by
            have hc1 := hsp hr; dsimp only at hc1; rw [hc1] at hres; exact hres), ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
      · have hmovF : (op == .ADD && imm == 0#64) = false := Bool.eq_false_iff.mpr hmov
        dsimp only [imm] at hmovF
        simp only [hmovF, Bool.false_eq_true, ↓reduceIte] at h
        cases w with
        | W64 =>
          simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, ↓reduceIte] at h
          cases hpt : partialAddSub64Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) .conc imm with
          | none => rw [hpt] at h; nomatch h
          | some resTag =>
            rw [hpt] at h; unfold fastExecAddSubImm at h
            obtain ⟨hres, hfl⟩ := partialAddSub64Tag_sound hag.mem (readReg64_agrees hag rn) (t2 := .conc) (ySh := imm) (yRe := imm) rfl hpt
            exact addSub_write_step_sound hag hgm hres hfl h
        | W32 =>
          simp only [show (RegWidth.W32 == RegWidth.W64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | addSubShift w op rd rn rm shift amount =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execAddSubShift]
    by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      unfold fastExecAddSubShift
      have hxeq := readReg_eq_of_concForWidth hag hc.1
      have hyeq := readReg_eq_of_concForWidth hag hc.2
      have hck : setGprTagChecked { ps with
          fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) none).1)
            (evalAddSub w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) none).2).advancePC,
          pstatePoison := if op.setsFlags then false else ps.pstatePoison } rd .conc =
          some ({ ps with
            fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) none).1)
              (evalAddSub w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) none).2).advancePC,
            pstatePoison := if op.setsFlags then false else ps.pstatePoison }.setGprTag rd .conc) := by
        simp [setGprTagChecked]
      exact addSub_write_step_sound hag hgm (by rw [hxeq, hyeq]; cases w <;> rfl) (fun _ => by rw [hxeq, hyeq]) hck
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      cases w with
      | W32 =>
        simp only [show (RegWidth.W32 == RegWidth.W64) = false from rfl, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      | W64 =>
        by_cases hok : (ps.getGprTag rm == .conc || amount == 0) = true
        · simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, Bool.true_and, hok, ↓reduceIte] at h
          simp only [Bool.or_eq_true, beq_iff_eq] at hok
          set ySh := shiftVal .W64 (ps.fs.readReg64 rm) shift amount
          set t2 := if ps.getGprTag rm == .conc then RegTag.conc else ps.getGprTag rm
          have hy_ag : RegTag.Agrees ρ ps.mmaps.length ySh (shiftVal .W64 (s.readReg64 rm) shift amount) t2 := by
            by_cases hcm : ps.getGprTag rm = .conc
            · dsimp only [ySh, t2]; rw [hcm]; simp only [beq_self_eq_true, ↓reduceIte, RegTag.Agrees]
              rw [readReg64_eq_of_conc hag hcm]
            · have hamt : amount = 0 := hok.resolve_left hcm
              subst hamt
              dsimp only [ySh, t2]
              rw [beq_false_of_ne hcm]; simp only [Bool.false_eq_true, ↓reduceIte, shiftVal_64_zero]
              exact readReg64_agrees hag rm
          cases hpt : partialAddSub64Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) t2 ySh with
          | none => rw [hpt] at h; nomatch h
          | some resTag =>
            rw [hpt] at h; unfold fastExecAddSubShift at h
            obtain ⟨hres, hfl⟩ := partialAddSub64Tag_sound hag.mem (readReg64_agrees hag rn) hy_ag hpt
            exact addSub_write_step_sound hag hgm hres hfl h
        · simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, Bool.true_and,
            Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt]
    let rmConcForExt : Bool :=
      match ext with
      | .UXTB | .SXTB => regTagLowBytesConc (ps.getGprTag rm) 1
      | .UXTH | .SXTH => regTagLowBytesConc (ps.getGprTag rm) 2
      | .UXTW | .SXTW => regTagLowBytesConc (ps.getGprTag rm) 4
      | .UXTX | .SXTX => ps.getGprTag rm == .conc
    have h_eq : fastEvalInstPartial (.addSubExt w op rd rn rm ext amount) ps =
      (if regTagIsConcForWidth w (ps.getGprTag rn) && rmConcForExt then
          some ({ ps with fs := fastExecAddSubExt w op rd rn rm ext amount ps.fs,
                          pstatePoison := if op.setsFlags then false else ps.pstatePoison }.setGprTag rd .conc)
        else if w == .W64 && (rmConcForExt || ((ext == .UXTX || ext == .SXTX) && amount == 0)) then
          match partialAddSub64Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn)
              (if rmConcForExt then RegTag.conc else ps.getGprTag rm)
              (extendVal .W64 (ps.fs.readReg64 rm) ext amount) with
          | none => none
          | some resTag =>
            setGprTagChecked { ps with fs := fastExecAddSubExt w op rd rn rm ext amount ps.fs,
                                       pstatePoison := if op.setsFlags then false else ps.pstatePoison } rd resTag
        else none) := by
      dsimp only [fastEvalInstPartial, rmConcForExt]
      cases ext <;> rfl
    rw [h_eq] at h
    by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && rmConcForExt) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      unfold fastExecAddSubExt
      have hxeq := readReg_eq_of_concForWidth hag hc.1
      have hyeq := extendVal_eq_of_lowBytes (w := w) (ext := ext) (amount := amount)
        (readReg64_agrees hag rm) (by have hcm := hc.2; dsimp only [rmConcForExt] at hcm; cases ext <;> exact hcm)
      have hck : setGprTagChecked { ps with
          fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) (extendVal w (ps.fs.readReg64 rm) ext amount) none).1)
            (evalAddSub w op (ps.fs.readReg w rn) (extendVal w (ps.fs.readReg64 rm) ext amount) none).2).advancePC,
          pstatePoison := if op.setsFlags then false else ps.pstatePoison } rd .conc =
          some ({ ps with
            fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) (extendVal w (ps.fs.readReg64 rm) ext amount) none).1)
              (evalAddSub w op (ps.fs.readReg w rn) (extendVal w (ps.fs.readReg64 rm) ext amount) none).2).advancePC,
            pstatePoison := if op.setsFlags then false else ps.pstatePoison }.setGprTag rd .conc) := by
        simp [setGprTagChecked]
      exact addSub_write_step_sound hag hgm (by rw [hxeq, hyeq]; cases w <;> rfl) (fun _ => by rw [hxeq, hyeq]) hck
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      cases w with
      | W32 =>
        simp only [show (RegWidth.W32 == RegWidth.W64) = false from rfl, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      | W64 =>
        by_cases hok : (rmConcForExt || ((ext == .UXTX || ext == .SXTX) && amount == 0)) = true
        · simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, Bool.true_and, hok, ↓reduceIte] at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
          have hy_ag : RegTag.Agrees ρ ps.mmaps.length (extendVal .W64 (ps.fs.readReg64 rm) ext amount)
              (extendVal .W64 (s.readReg64 rm) ext amount) (if rmConcForExt then RegTag.conc else ps.getGprTag rm) := by
            by_cases hcm : rmConcForExt = true
            · rw [hcm]; simp only [↓reduceIte, RegTag.Agrees]
              exact (extendVal_eq_of_lowBytes (w := .W64) (ext := ext) (amount := amount)
                (readReg64_agrees hag rm) (by dsimp only [rmConcForExt] at hcm; cases ext <;> exact hcm)).symm
            · have hxz := hok.resolve_left hcm
              have hamt : amount = 0 := hxz.2
              subst hamt
              rw [Bool.eq_false_iff.mpr hcm]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hxz_or : (ext == .UXTX || ext == .SXTX) = true := by simp [hxz.1]
              rw [extendVal_64_x_zero _ hxz_or, extendVal_64_x_zero _ hxz_or]
              exact readReg64_agrees hag rm
          cases hpt : partialAddSub64Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn)
              (if rmConcForExt then RegTag.conc else ps.getGprTag rm)
              (extendVal .W64 (ps.fs.readReg64 rm) ext amount) with
          | none => rw [hpt] at h; nomatch h
          | some resTag =>
            rw [hpt] at h; unfold fastExecAddSubExt at h
            obtain ⟨hres, hfl⟩ := partialAddSub64Tag_sound hag.mem (readReg64_agrees hag rn) hy_ag hpt
            exact addSub_write_step_sound hag hgm hres hfl h
        · simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, Bool.true_and,
            Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | logicalImm w op rd rn mask =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execLogicalImm]
    by_cases hc : regTagIsConcForWidth w (ps.getGprTag rn) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      unfold fastExecLogicalImm
      have hxeq := readReg_eq_of_concForWidth hag hc
      have hck : setGprTagChecked { ps with
          fs := (applyOptPState (ps.fs.writeReg w rd (evalLogical w op (ps.fs.readReg w rn) mask ps.fs.pstate).1)
            (evalLogical w op (ps.fs.readReg w rn) mask ps.fs.pstate).2).advancePC,
          pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps.pstatePoison } rd .conc =
          some ({ ps with
            fs := (applyOptPState (ps.fs.writeReg w rd (evalLogical w op (ps.fs.readReg w rn) mask ps.fs.pstate).1)
              (evalLogical w op (ps.fs.readReg w rn) mask ps.fs.pstate).2).advancePC,
            pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps.pstatePoison }.setGprTag rd .conc) := by
        simp [setGprTagChecked]
      exact logical_write_step_sound hag hgm
        (xSh := ps.fs.readReg w rn) (ySh := mask) (resTag := .conc)
        (by rw [hxeq, evalLogical_pstate_indep w op _ mask ps.fs.pstate s.pstate]; cases w <;> rfl)
        (fun _ => by rw [hxeq, evalLogical_pstate_indep w op _ mask ps.fs.pstate s.pstate]) hck
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      cases w with
      | W64 =>
        cases hpt : partialLogical64Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) .conc mask false with
        | none => rw [hpt] at h; nomatch h
        | some resTag =>
          rw [hpt] at h; unfold fastExecLogicalImm at h
          obtain ⟨hres, hfl⟩ := partialLogical64Tag_sound hag.mem (readReg64_agrees hag rn)
            (t2 := .conc) (ySh := mask) (yRe := mask) rfl
            (fun hf => absurd hf (by decide)) hpt ps.fs.pstate s.pstate
          exact logical_write_step_sound hag hgm hres hfl h
      | W32 =>
        cases hpt : partialLogical32Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) .conc mask false with
        | none => rw [hpt] at h; nomatch h
        | some resTag =>
          rw [hpt] at h; unfold fastExecLogicalImm at h
          have hmask32 : evalLogical .W32 op (ps.fs.readReg .W32 rn) mask ps.fs.pstate =
              evalLogical .W32 op (((ps.fs.readReg64 rn).truncate 32).zeroExtend 64) ((mask.truncate 32).zeroExtend 64) ps.fs.pstate ∧
              evalLogical .W32 op (s.readReg .W32 rn) mask s.pstate =
              evalLogical .W32 op (((s.readReg64 rn).truncate 32).zeroExtend 64) ((mask.truncate 32).zeroExtend 64) s.pstate := by
            have htr : ∀ (a b : BitVec 64) (p : PState),
                evalLogical .W32 op a b p = evalLogical .W32 op a ((b.truncate 32).zeroExtend 64) p := fun a b p => by
              cases op <;> (
                unfold evalLogical; dsimp only
                have h32 : ∀ v : BitVec 64, ((v.truncate 32).zeroExtend 64).truncate 32 = v.truncate 32 := fun v => by
                  apply BitVec.eq_of_getLsbD_eq; intro k hk
                  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, show k < 64 by omega]
                have h32_not : ∀ v : BitVec 64, (~~~((v.truncate 32).zeroExtend 64)).truncate 32 = (~~~v).truncate 32 := fun v => by
                  apply BitVec.eq_of_getLsbD_eq; intro k hk
                  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, show k < 64 by omega]
                have h32_and : ∀ x y : BitVec 64, (x &&& y).truncate 32 = x.truncate 32 &&& y.truncate 32 := fun x y => by
                  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hk]
                have h32_or : ∀ x y : BitVec 64, (x ||| y).truncate 32 = x.truncate 32 ||| y.truncate 32 := fun x y => by
                  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hk]
                have h32_xor : ∀ x y : BitVec 64, (x ^^^ y).truncate 32 = x.truncate 32 ^^^ y.truncate 32 := fun x y => by
                  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hk]
                simp only [h32_and, h32_or, h32_xor, h32_not, h32])
            exact ⟨htr _ mask _, htr _ mask _⟩
          obtain ⟨hres, hfl⟩ := partialLogical32Tag_sound hag.mem (readReg64_agrees hag rn)
            (t2 := .conc) (ySh := mask) (yRe := mask) rfl
            (fun hf => absurd hf (by decide)) hpt ps.fs.pstate s.pstate
          have hres' : RegTag.Agrees ρ ps.mmaps.length
              (((evalLogical .W32 op (ps.fs.readReg .W32 rn) mask ps.fs.pstate).1.truncate 32).zeroExtend 64)
              (((evalLogical .W32 op (s.readReg .W32 rn) mask s.pstate).1.truncate 32).zeroExtend 64) resTag := by
            rw [hmask32.1, hmask32.2]; exact hres
          have hfl' : (op == .ANDS || op == .BICS) = true →
              (evalLogical .W32 op (ps.fs.readReg .W32 rn) mask ps.fs.pstate).2 =
              (evalLogical .W32 op (s.readReg .W32 rn) mask s.pstate).2 := by
            rw [hmask32.1, hmask32.2]; exact hfl
          exact logical_write_step_sound hag hgm hres' hfl' h
  | logicalShift w op rd rn rm shift amount =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execLogicalShift]
    by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      unfold fastExecLogicalShift
      have hxeq := readReg_eq_of_concForWidth hag hc.1
      have hyeq := readReg_eq_of_concForWidth hag hc.2
      have hck : setGprTagChecked { ps with
          fs := (applyOptPState (ps.fs.writeReg w rd (evalLogical w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) ps.fs.pstate).1)
            (evalLogical w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) ps.fs.pstate).2).advancePC,
          pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps.pstatePoison } rd .conc =
          some ({ ps with
            fs := (applyOptPState (ps.fs.writeReg w rd (evalLogical w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) ps.fs.pstate).1)
              (evalLogical w op (ps.fs.readReg w rn) (shiftVal w (ps.fs.readReg w rm) shift amount) ps.fs.pstate).2).advancePC,
            pstatePoison := if (op == LogicalOp.ANDS || op == LogicalOp.BICS) then false else ps.pstatePoison }.setGprTag rd .conc) := by
        simp [setGprTagChecked]
      exact logical_write_step_sound hag hgm
        (xSh := ps.fs.readReg w rn) (ySh := shiftVal w (ps.fs.readReg w rm) shift amount) (resTag := .conc)
        (by rw [hxeq, hyeq, evalLogical_pstate_indep w op _ _ ps.fs.pstate s.pstate]; cases w <;> rfl)
        (fun _ => by rw [hxeq, hyeq, evalLogical_pstate_indep w op _ _ ps.fs.pstate s.pstate]) hck
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hok : (amount == 0 || regTagIsConcForWidth w (ps.getGprTag rm)) = true
      · simp only [hok, ↓reduceIte] at h
        simp only [Bool.or_eq_true, beq_iff_eq] at hok
        set ySh := shiftVal w (ps.fs.readReg w rm) shift amount
        set t2 := if regTagIsConcForWidth w (ps.getGprTag rm) then RegTag.conc else ps.getGprTag rm
        cases w with
        | W64 =>
          have hy_ag : RegTag.Agrees ρ ps.mmaps.length ySh (shiftVal .W64 (s.readReg .W64 rm) shift amount) t2 := by
            by_cases hcm : regTagIsConcForWidth .W64 (ps.getGprTag rm) = true
            · dsimp only [ySh, t2]; rw [hcm]; simp only [↓reduceIte, RegTag.Agrees]
              rw [readReg_eq_of_concForWidth hag hcm]
            · have hamt : amount = 0 := hok.resolve_right hcm
              subst hamt
              dsimp only [ySh, t2]; rw [Bool.eq_false_iff.mpr hcm]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [shiftVal_64_zero, shiftVal_64_zero]; exact readReg64_agrees hag rm
          have hsame : (rn == rm && amount == 0) = true →
              ps.fs.readReg64 rn = ySh ∧ s.readReg64 rn = shiftVal .W64 (s.readReg .W64 rm) shift amount := by
            intro hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs
            have hr := reg_eq_of_beq hs.1
            rcases hs with ⟨_, rfl⟩; subst hr
            dsimp only [ySh]; rw [shiftVal_64_zero, shiftVal_64_zero]; exact ⟨rfl, rfl⟩
          cases hpt : partialLogical64Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) t2 ySh (rn == rm && amount == 0) with
          | none => rw [hpt] at h; nomatch h
          | some resTag =>
            rw [hpt] at h; unfold fastExecLogicalShift at h
            obtain ⟨hres, hfl⟩ := partialLogical64Tag_sound hag.mem (readReg64_agrees hag rn) hy_ag hsame hpt ps.fs.pstate s.pstate
            exact logical_write_step_sound hag hgm hres hfl h
        | W32 =>
          have hy_ag_raw : RegTag.Agrees ρ ps.mmaps.length
              (if regTagIsConcForWidth .W32 (ps.getGprTag rm) then ySh else ps.fs.readReg64 rm)
              (if regTagIsConcForWidth .W32 (ps.getGprTag rm) then shiftVal .W32 (s.readReg .W32 rm) shift amount else s.readReg64 rm) t2 := by
            by_cases hcm : regTagIsConcForWidth .W32 (ps.getGprTag rm) = true
            · dsimp only [t2, ySh]; rw [hcm]; simp only [↓reduceIte, RegTag.Agrees]
              rw [readReg_eq_of_concForWidth hag hcm]
            · dsimp only [t2]; rw [Bool.eq_false_iff.mpr hcm]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact readReg64_agrees hag rm
          have hy_tr32 :
              ((if regTagIsConcForWidth .W32 (ps.getGprTag rm) then ySh else ps.fs.readReg64 rm).truncate 32).zeroExtend 64 = ySh ∧
              ((if regTagIsConcForWidth .W32 (ps.getGprTag rm) then shiftVal .W32 (s.readReg .W32 rm) shift amount else s.readReg64 rm).truncate 32).zeroExtend 64 =
                shiftVal .W32 (s.readReg .W32 rm) shift amount := by
            have hidem : ∀ v : BitVec 32, ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := fun v => by
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
              by_cases hk32 : k < 32
              · simp [hk32]
              · simp [hk32, bv_getLsbD_ge (w := 32) v (i := k) (by omega)]
            by_cases hcm : regTagIsConcForWidth .W32 (ps.getGprTag rm) = true
            · simp only [hcm, ↓reduceIte]; dsimp only [ySh, shiftVal]; exact ⟨hidem _, hidem _⟩
            · have hamt : amount = 0 := hok.resolve_right hcm
              subst hamt
              simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte]
              dsimp only [ySh]; rw [shiftVal_32_zero, shiftVal_32_zero]
              simp only [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32, hidem]
              exact ⟨trivial, trivial⟩
          have hsame : (rn == rm && amount == 0) = true →
              (ps.fs.readReg64 rn).truncate 32 = (if regTagIsConcForWidth .W32 (ps.getGprTag rm) then ySh else ps.fs.readReg64 rm).truncate 32 ∧
              (s.readReg64 rn).truncate 32 = (if regTagIsConcForWidth .W32 (ps.getGprTag rm) then shiftVal .W32 (s.readReg .W32 rm) shift amount else s.readReg64 rm).truncate 32 := by
            intro hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs
            have hr := reg_eq_of_beq hs.1
            rcases hs with ⟨_, rfl⟩; subst hr
            by_cases hcm : regTagIsConcForWidth .W32 (ps.getGprTag rn) = true
            · simp only [hcm, ↓reduceIte]; dsimp only [ySh]
              rw [shiftVal_32_zero, shiftVal_32_zero]
              have ht : ∀ v : BitVec 64, (((v.truncate 32).zeroExtend 64).truncate 32) = v.truncate 32 := fun v => by
                apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, show k < 64 by omega]
              simp only [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32, ht]
              exact ⟨trivial, trivial⟩
            · simp [Bool.eq_false_iff.mpr hcm]
          cases hpt : partialLogical32Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) t2 ySh (rn == rm && amount == 0) with
          | none => rw [hpt] at h; nomatch h
          | some resTag =>
            rw [hpt] at h; unfold fastExecLogicalShift at h
            have hpt' : partialLogical32Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) t2
                (if regTagIsConcForWidth .W32 (ps.getGprTag rm) then ySh else ps.fs.readReg64 rm)
                (rn == rm && amount == 0) = some resTag := by
              by_cases hcm : regTagIsConcForWidth .W32 (ps.getGprTag rm) = true
              · simp only [hcm, ↓reduceIte]; exact hpt
              · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte]
                have htr_y : (ps.fs.readReg64 rm).truncate 32 = ySh.truncate 32 := by
                  have h1 := hy_tr32.1
                  simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at h1
                  have h2 := congrArg (BitVec.truncate 32) h1
                  simpa [BitVec.truncate, BitVec.zeroExtend] using h2
                have h32_indep : ∀ y1 y2 : BitVec 64, y1.truncate 32 = y2.truncate 32 →
                    partialLogical32Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) t2 y1 (rn == rm && amount == 0) =
                    partialLogical32Tag op (ps.getGprTag rn) (ps.fs.readReg64 rn) t2 y2 (rn == rm && amount == 0) := by
                  intro y1 y2 htr12
                  unfold partialLogical32Tag
                  have htr_ext : (y1.truncate 32).zeroExtend 64 = (y2.truncate 32).zeroExtend 64 := by rw [htr12]
                  rw [htr_ext]
                rw [h32_indep _ ySh htr_y]; exact hpt
            obtain ⟨hres, hfl⟩ := partialLogical32Tag_sound hag.mem (readReg64_agrees hag rn) hy_ag_raw hsame hpt' ps.fs.pstate s.pstate
            rw [hy_tr32.1, hy_tr32.2] at hres hfl
            exact logical_write_step_sound hag hgm hres hfl h
      · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | bitfield w op rd rn immr imms =>
    dsimp only [fastEvalInstPartial] at h; dsimp only [execInstPure, execBitfield]
    by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && (op != .BFM || regTagIsConcForWidth w (ps.getGprTag rd))) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      unfold fastExecBitfield
      have hsrc := readReg_eq_of_concForWidth hag hc.1
      have hev_eq : evalBitfield w op (ps.fs.readReg w rd) (ps.fs.readReg w rn) immr imms =
          evalBitfield w op (s.readReg w rd) (s.readReg w rn) immr imms := by
        rw [hsrc]
        cases op with
        | UBFM | SBFM =>
          unfold evalBitfield; split <;> try rfl
          all_goals split <;> try rfl
          all_goals split <;> try rfl
          all_goals split <;> rfl
        | BFM =>
          have hdst : regTagIsConcForWidth w (ps.getGprTag rd) = true := by
            have h2 := hc.2
            simp only [show (BitfieldOp.BFM != BitfieldOp.BFM) = false from rfl, Bool.false_or] at h2
            exact h2
          rw [readReg_eq_of_concForWidth hag hdst]
      dsimp only; rw [hev_eq]
      refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      let maxBit := match w with | .W64 => 63 | .W32 => 31
      let okConc : Bool :=
        if (op == .UBFM || op == .SBFM) && decide (immr ≤ imms && imms ≤ maxBit) then
          if op == .UBFM && decide (imms < 12) then
            match ps.getGprTag rn with
            | .relPtr _ _ => true
            | _ => regTagByteRangeConc (ps.getGprTag rn) (immr / 8) (imms / 8)
          else
            regTagByteRangeConc (ps.getGprTag rn) (immr / 8) (imms / 8)
        else false
      change (if okConc then
          some ({ ps with fs := fastExecBitfield w op rd rn immr imms ps.fs }.setGprTag rd .conc)
        else none) = some ps' at h
      by_cases hok : okConc = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at h; subst h
        dsimp only [okConc] at hok
        by_cases hus : ((op == .UBFM || op == .SBFM) && decide (immr ≤ imms && imms ≤ maxBit)) = true
        · simp only [hus, ↓reduceIte] at hok
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hus
          have hop : op = .UBFM ∨ op = .SBFM := by
            cases op <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hus.1 (by decide)
          obtain ⟨hle, hmax⟩ := hus.2
          have hmax63 : imms ≤ 63 := by cases w <;> (dsimp only [maxBit] at hmax; omega)
          have hbits : ∀ k, immr ≤ k → k ≤ imms →
              (ps.fs.readReg w rn).getLsbD k = (s.readReg w rn).getLsbD k := by
            intro k hk1 hk2
            have hk_lt32 : w = .W32 → k < 32 := by
              intro hw; subst hw; dsimp only [maxBit] at hmax; omega
            have hreg_eq : (ps.fs.readReg w rn).getLsbD k = (ps.fs.readReg64 rn).getLsbD k ∧
                (s.readReg w rn).getLsbD k = (s.readReg64 rn).getLsbD k := by
              cases w with
              | W64 => exact ⟨rfl, rfl⟩
              | W32 =>
                have hk32 : k < 32 := hk_lt32 rfl
                simp [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32,
                  BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk32, show k < 64 by omega]
            rw [hreg_eq.1, hreg_eq.2]
            have hbyte_bit : ∀ v : BitVec 64, v.getLsbD k = (v.extractLsb' (8 * (k / 8)) 8).getLsbD (k % 8) := fun v => by
              simp only [BitVec.getLsbD_extractLsb', show k % 8 < 8 by omega, decide_true, Bool.true_and]
              congr 1; omega
            by_cases hlow12 : (op == .UBFM && decide (imms < 12)) = true
            · simp only [hlow12, ↓reduceIte] at hok
              cases htg : ps.getGprTag rn with
              | relPtr id off =>
                have hra := readReg64_agrees hag rn; rw [htg] at hra
                rcases hra with ⟨hid, hsh, hre⟩
                obtain ⟨_, halign, _, hcnt⟩ := mmap_bounds_of_lt hag.mem hid
                obtain ⟨_, _, _, hsh_align⟩ := shadowBaseOfId_props hcnt
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hlow12
                rw [hsh, hre, bv64_add_getLsbD_lt12 hsh_align (by omega), bv64_add_getLsbD_lt12 halign (by omega)]
              | conc | unknown | bytes _ =>
                rw [htg] at hok
                have heq := regTagByteRangeConc_eq (readReg64_agrees hag rn) (by rw [htg]; exact hok)
                  (k / 8) (by omega) (by omega) (by omega)
                rw [hbyte_bit, hbyte_bit, heq]
            · simp only [Bool.eq_false_iff.mpr hlow12, Bool.false_eq_true, ↓reduceIte] at hok
              have heq := regTagByteRangeConc_eq (readReg64_agrees hag rn) hok
                (k / 8) (by omega) (by omega) (by omega)
              rw [hbyte_bit, hbyte_bit, heq]
          unfold fastExecBitfield; dsimp only
          rw [evalBitfield_eq_of_bits_eq hop hle hmax hbits]
          refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
        · simp only [Bool.eq_false_iff.mpr hus, Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | extr w rd rn rm lsb =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      unfold fastExecExtr
      cases w with
      | W32 =>
        have hrn : ps.fs.readReg32 rn = s.readReg32 rn := readReg32_eq_of_low4 hag hc.1
        have hrm : ps.fs.readReg32 rm = s.readReg32 rm := readReg32_eq_of_low4 hag hc.2
        rw [hrn, hrm]
        refine ⟨agrees_writeReg_advancePC_conc hag .W32 rd _, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
      | W64 =>
        have hrn : ps.fs.readReg64 rn = s.readReg64 rn := readReg_eq_of_concForWidth hag hc.1
        have hrm : ps.fs.readReg64 rm = s.readReg64 rm := readReg_eq_of_concForWidth hag hc.2
        rw [hrn, hrm]
        refine ⟨agrees_writeReg_advancePC_conc hag .W64 rd _, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | condCompareReg w isSub rn rm nzcv cond =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execCondCompare]
    by_cases hbad : (!(cond == .AL || cond == .NV) && ps.pstatePoison) = true
    · simp only [hbad, ↓reduceIte] at h; nomatch h
    · have hbadF := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
      have hch_eq := conditionHolds_agree hag hbadF
      by_cases hch : ConditionHolds cond ps.fs.pstate = true
      · simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rw [← hch_eq, hch]; simp only [↓reduceIte]
        by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm)) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hc
          unfold fastExecCondCompare; simp only [hch, Bool.false_eq_true, ↓reduceIte]
          rw [readReg_eq_of_concForWidth hag hc.1, readReg_eq_of_concForWidth hag hc.2]
          have hsf : (if isSub then AddSubOp.SUBS else AddSubOp.ADDS).setsFlags = true := by cases isSub <;> rfl
          obtain ⟨p, hp⟩ := (evalAddSub_flags_spec w (if isSub then .SUBS else .ADDS) (s.readReg w rn) (s.readReg w rm) none).1 hsf
          rw [hp]; dsimp only [applyOptPState]
          exact ⟨agrees_advancePC (agrees_setPState hag p), keepsFrozen_refl _, guardedPreserved_refl _ _,
            guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
          cases w with
          | W64 =>
            simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, ↓reduceIte] at h
            cases hpt : partialAddSub64Tag (if isSub then .SUBS else .ADDS) (ps.getGprTag rn)
                (ps.fs.readReg64 rn) (ps.getGprTag rm) (ps.fs.readReg64 rm) with
            | none => rw [hpt] at h; nomatch h
            | some _ =>
              rw [hpt] at h; injection h with h; subst h
              unfold fastExecCondCompare; simp only [hch, Bool.false_eq_true, ↓reduceIte]
              have hsf : (if isSub then AddSubOp.SUBS else AddSubOp.ADDS).setsFlags = true := by cases isSub <;> rfl
              obtain ⟨_, hfl⟩ := partialAddSub64Tag_sound hag.mem (readReg64_agrees hag rn) (readReg64_agrees hag rm) hpt
              have hfl_eq := hfl hsf
              obtain ⟨p, hp⟩ := (evalAddSub_flags_spec .W64 (if isSub then .SUBS else .ADDS) (s.readReg64 rn) (s.readReg64 rm) none).1 hsf
              have hps : (evalAddSub .W64 (if isSub then .SUBS else .ADDS) (ps.fs.readReg64 rn) (ps.fs.readReg64 rm) none).2 = some p :=
                hfl_eq.trans hp
              dsimp only [FastState.readReg, CpuState.readReg]
              rw [hps, hp]; dsimp only [applyOptPState]
              exact ⟨agrees_advancePC (agrees_setPState hag p), keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
          | W32 =>
            simp only [show (RegWidth.W32 == RegWidth.W64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      · have hchF := Bool.eq_false_iff.mpr hch
        simp only [hchF, Bool.not_false, ↓reduceIte, Option.some.injEq] at h; subst h
        rw [← hch_eq, hchF]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨agrees_advancePC (agrees_setPState hag (PState.ofBits4 nzcv)),
          keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
  | condCompareImm w isSub rn imm5 nzcv cond =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execCondCompare]
    by_cases hbad : (!(cond == .AL || cond == .NV) && ps.pstatePoison) = true
    · simp only [hbad, ↓reduceIte] at h; nomatch h
    · have hbadF := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
      have hch_eq := conditionHolds_agree hag hbadF
      by_cases hch : ConditionHolds cond ps.fs.pstate = true
      · simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rw [← hch_eq, hch]; simp only [↓reduceIte]
        by_cases hc : regTagIsConcForWidth w (ps.getGprTag rn) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
          unfold fastExecCondCompare; simp only [hch, Bool.false_eq_true, ↓reduceIte]
          rw [readReg_eq_of_concForWidth hag hc]
          have hsf : (if isSub then AddSubOp.SUBS else AddSubOp.ADDS).setsFlags = true := by cases isSub <;> rfl
          obtain ⟨p, hp⟩ := (evalAddSub_flags_spec w (if isSub then .SUBS else .ADDS) (s.readReg w rn) (imm5.zeroExtend 64) none).1 hsf
          rw [hp]; dsimp only [applyOptPState]
          exact ⟨agrees_advancePC (agrees_setPState hag p), keepsFrozen_refl _, guardedPreserved_refl _ _,
            guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
          cases w with
          | W64 =>
            simp only [show (RegWidth.W64 == RegWidth.W64) = true from rfl, ↓reduceIte] at h
            cases hpt : partialAddSub64Tag (if isSub then .SUBS else .ADDS) (ps.getGprTag rn)
                (ps.fs.readReg64 rn) .conc (imm5.zeroExtend 64) with
            | none => rw [hpt] at h; nomatch h
            | some _ =>
              rw [hpt] at h; injection h with h; subst h
              unfold fastExecCondCompare; simp only [hch, Bool.false_eq_true, ↓reduceIte]
              have hsf : (if isSub then AddSubOp.SUBS else AddSubOp.ADDS).setsFlags = true := by cases isSub <;> rfl
              obtain ⟨_, hfl⟩ := partialAddSub64Tag_sound hag.mem (readReg64_agrees hag rn) (t2 := .conc) (ySh := imm5.zeroExtend 64) (yRe := imm5.zeroExtend 64) rfl hpt
              have hfl_eq := hfl hsf
              obtain ⟨p, hp⟩ := (evalAddSub_flags_spec .W64 (if isSub then .SUBS else .ADDS) (s.readReg64 rn) (imm5.zeroExtend 64) none).1 hsf
              have hps : (evalAddSub .W64 (if isSub then .SUBS else .ADDS) (ps.fs.readReg64 rn) (imm5.zeroExtend 64) none).2 = some p :=
                hfl_eq.trans hp
              dsimp only [FastState.readReg, CpuState.readReg]
              rw [hps, hp]; dsimp only [applyOptPState]
              exact ⟨agrees_advancePC (agrees_setPState hag p), keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
          | W32 =>
            simp only [show (RegWidth.W32 == RegWidth.W64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
      · have hchF := Bool.eq_false_iff.mpr hch
        simp only [hchF, Bool.not_false, ↓reduceIte, Option.some.injEq] at h; subst h
        rw [← hch_eq, hchF]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨agrees_advancePC (agrees_setPState hag (PState.ofBits4 nzcv)),
          keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
  | condSelect w op rd rn rm cond =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execCondSelect]
    by_cases hbad : (!(cond == .AL || cond == .NV) && ps.pstatePoison) = true
    · simp only [hbad, ↓reduceIte] at h; nomatch h
    · have hbadF := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
      have hch_eq := conditionHolds_agree hag hbadF
      by_cases hch : ConditionHolds cond ps.fs.pstate = true
      · simp only [hch, ↓reduceIte] at h
        rw [← hch_eq, hch]; simp only [↓reduceIte]
        obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim h
        unfold fastExecCondSelect; simp only [hch, ↓reduceIte]
        cases w with
        | W64 =>
          have hres := readReg64_agrees hag rn
          refine ⟨agrees_writeReg_advancePC_tag hag .W64 rd hres (fun hr => by
            have hc := hsp hr; dsimp only at hc; rw [hc] at hres; exact hres), ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
        | W32 =>
          have hidem : ∀ v : BitVec 64, (((v.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
              (v.truncate 32).zeroExtend 64 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
            cases decide (k < 32) <;> rfl
          have hres : RegTag.Agrees ρ ps.mmaps.length
              (((ps.fs.readReg .W32 rn).truncate 32).zeroExtend 64)
              (((s.readReg .W32 rn).truncate 32).zeroExtend 64) (regTagTrunc32 (ps.getGprTag rn)) := by
            unfold regTagTrunc32
            simpa only [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32, hidem] using
              regTag_trunc32_agrees (readReg64_agrees hag rn)
          refine ⟨agrees_writeReg_advancePC_tag hag .W32 rd hres (fun hr => by
            have hc := hsp hr; dsimp only at hc; rw [hc] at hres; exact hres), ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
      · have hchF := Bool.eq_false_iff.mpr hch
        simp only [hchF, Bool.false_eq_true, ↓reduceIte] at h
        rw [← hch_eq, hchF]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases op with
        | CSEL =>
          obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim h
          unfold fastExecCondSelect; simp only [hchF, Bool.false_eq_true, ↓reduceIte]
          cases w with
          | W64 =>
            have hres := readReg64_agrees hag rm
            refine ⟨agrees_writeReg_advancePC_tag hag .W64 rd hres (fun hr => by
              have hc := hsp hr; dsimp only at hc; rw [hc] at hres; exact hres), ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
          | W32 =>
            have hidem : ∀ v : BitVec 64, (((v.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
                (v.truncate 32).zeroExtend 64 := fun v => by
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
              cases decide (k < 32) <;> rfl
            have hres : RegTag.Agrees ρ ps.mmaps.length
                (((ps.fs.readReg .W32 rm).truncate 32).zeroExtend 64)
                (((s.readReg .W32 rm).truncate 32).zeroExtend 64) (regTagTrunc32 (ps.getGprTag rm)) := by
              unfold regTagTrunc32
              simpa only [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32, hidem] using
                regTag_trunc32_agrees (readReg64_agrees hag rm)
            refine ⟨agrees_writeReg_advancePC_tag hag .W32 rd hres (fun hr => by
              have hc := hsp hr; dsimp only at hc; rw [hc] at hres; exact hres), ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
        | CSINC =>
          dsimp only at h
          by_cases hc : regTagIsConcForWidth w (ps.getGprTag rm) = true
          · simp only [hc, ↓reduceIte] at h
            obtain ⟨rfl, _⟩ := setGprTagChecked_elim h
            unfold fastExecCondSelect; simp only [hchF, Bool.false_eq_true, ↓reduceIte, readReg_eq_of_concForWidth hag hc]
            refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
            cases w with
            | W32 => nomatch h
            | W64 =>
              cases htg : ps.getGprTag rm with
              | conc | unknown | bytes _ => rw [htg] at h; nomatch h
              | relPtr id off =>
                rw [htg] at h; obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim h
                unfold fastExecCondSelect; simp only [hchF, Bool.false_eq_true, ↓reduceIte]
                have hra := readReg64_agrees hag rm; rw [htg] at hra
                rcases hra with ⟨hid, hsh, hre⟩
                have hres : RegTag.Agrees ρ ps.mmaps.length (ps.fs.readReg .W64 rm + 1#64) (s.readReg .W64 rm + 1#64)
                    (.relPtr id (off + 1#64)) :=
                  ⟨hid, by dsimp only [FastState.readReg]; rw [hsh, BitVec.add_assoc],
                        by dsimp only [CpuState.readReg]; rw [hre, BitVec.add_assoc]⟩
                refine ⟨agrees_writeReg_advancePC_tag hag .W64 rd hres (fun hr => by
                  have hc1 := hsp hr; cases hc1), ?_, ?_, ?_⟩
                · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
                · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
                · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
        | CSINV | CSNEG =>
          dsimp only at h
          by_cases hc : regTagIsConcForWidth w (ps.getGprTag rm) = true
          · simp only [hc, ↓reduceIte] at h
            obtain ⟨rfl, _⟩ := setGprTagChecked_elim h
            unfold fastExecCondSelect; simp only [hchF, Bool.false_eq_true, ↓reduceIte, readReg_eq_of_concForWidth hag hc]
            refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | dataProc1 w op rd rn =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execDataProc1]
    by_cases hc : regTagIsConcForWidth w (ps.getGprTag rn) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      unfold fastExecDataProc1; simp only [fastReverseBits_eq, readReg_eq_of_concForWidth hag hc]
      refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | dataProc2 w op rd rn rm =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure, execDataProc2]
    by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      unfold fastExecDataProc2
      simp only [readReg_eq_of_concForWidth hag hc.1, readReg_eq_of_concForWidth hag hc.2]
      refine ⟨agrees_writeReg_advancePC_conc hag w rd _, ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
      · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
      · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | dataProc3 w op rd rn rm ra =>
    dsimp only [execInstPure, execDataProc3]
    let argsConc : Bool :=
      match op with
      | .MADD | .MSUB =>
        regTagIsConcForWidth w (ps.getGprTag rn) &&
        regTagIsConcForWidth w (ps.getGprTag rm) &&
        regTagIsConcForWidth w (ps.getGprTag ra)
      | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
        regTagLowBytesConc (ps.getGprTag rn) 4 &&
        regTagLowBytesConc (ps.getGprTag rm) 4 &&
        ps.getGprTag ra == .conc
      | .SMULH | .UMULH =>
        ps.getGprTag rn == .conc && ps.getGprTag rm == .conc
    have h_eq : fastEvalInstPartial (.dataProc3 w op rd rn rm ra) ps =
      (if argsConc then
          some ({ ps with fs := fastExecDataProc3 w op rd rn rm ra ps.fs }.setGprTag rd .conc)
        else if w == .W64 && op == .MADD && ps.getGprTag rn == .conc && ps.getGprTag rm == .conc then
          match ps.getGprTag ra with
          | .relPtr id off =>
            setGprTagChecked { ps with fs := fastExecDataProc3 w op rd rn rm ra ps.fs } rd
              (.relPtr id (off + ps.fs.readReg64 rn * ps.fs.readReg64 rm))
          | _ => none
        else none) := by
      dsimp only [fastEvalInstPartial, argsConc]
      cases op <;> rfl
    rw [h_eq] at h
    by_cases hc : argsConc = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      dsimp only [argsConc] at hc
      unfold fastExecDataProc3
      have hfin : ∀ (w' : Width) (v : BitVec 64),
          ({ ps with fs := (ps.fs.writeReg w' rd v).advancePC }.setGprTag rd .conc).Agrees ρ
            ((s.writeReg w' rd v).advancePC) ∧
          s.mem.KeepsFrozen ((s.writeReg w' rd v).advancePC).mem ∧
          GuardedPreserved ps.guardedStatic s.mem ((s.writeReg w' rd v).advancePC).mem ∧
          GuardedStaticMapped ({ ps with fs := (ps.fs.writeReg w' rd v).advancePC }.setGprTag rd .conc) := by
        intro w' v
        refine ⟨agrees_writeReg_advancePC_conc hag w' rd v, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
      cases op with
      | MADD | MSUB =>
        simp only [Bool.and_eq_true] at hc
        cases w with
        | W32 =>
          dsimp only
          rw [readReg32_eq_of_low4 hag hc.1.1, readReg32_eq_of_low4 hag hc.1.2, readReg32_eq_of_low4 hag hc.2]
          exact hfin .W32 _
        | W64 =>
          simp only [regTagIsConcForWidth, beq_iff_eq] at hc
          dsimp only
          rw [readReg64_eq_of_conc hag hc.1.1, readReg64_eq_of_conc hag hc.1.2, readReg64_eq_of_conc hag hc.2]
          exact hfin .W64 _
      | SMADDL | SMSUBL | UMADDL | UMSUBL =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        dsimp only
        rw [readReg32_eq_of_low4 hag hc.1.1, readReg32_eq_of_low4 hag hc.1.2, readReg64_eq_of_conc hag hc.2]
        exact hfin w _
      | SMULH | UMULH =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        dsimp only
        rw [readReg64_eq_of_conc hag hc.1, readReg64_eq_of_conc hag hc.2]
        exact hfin w _
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmadd : (w == .W64 && op == .MADD && ps.getGprTag rn == .conc && ps.getGprTag rm == .conc) = true
      · simp only [hmadd, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hmadd
        obtain ⟨⟨⟨hw64, hopM⟩, hcn⟩, hcm⟩ := hmadd
        have hw : w = .W64 := by cases w <;> first | rfl | exact absurd hw64 (by decide)
        have hop : op = .MADD := by cases op <;> first | rfl | exact absurd hopM (by decide)
        subst hw hop
        cases htg : ps.getGprTag ra with
        | conc | unknown | bytes _ => rw [htg] at h; nomatch h
        | relPtr id off =>
          rw [htg] at h; obtain ⟨rfl, hsp⟩ := setGprTagChecked_elim h
          unfold fastExecDataProc3
          have hra := readReg64_agrees hag ra; rw [htg] at hra
          rcases hra with ⟨hid, hsh, hre⟩
          rw [readReg64_eq_of_conc hag hcn, readReg64_eq_of_conc hag hcm]
          have hres : RegTag.Agrees ρ ps.mmaps.length
              (ps.fs.readReg64 ra + s.readReg64 rn * s.readReg64 rm)
              (s.readReg64 ra + s.readReg64 rn * s.readReg64 rm)
              (.relPtr id (off + s.readReg64 rn * s.readReg64 rm)) :=
            ⟨hid, by rw [hsh, BitVec.add_assoc], by rw [hre, BitVec.add_assoc]⟩
          refine ⟨agrees_writeReg_advancePC_tag hag .W64 rd hres (fun hr => by
            have hc1 := hsp hr; cases hc1), ?_, ?_, ?_⟩
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _
          · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg_mem]))
      · simp only [Bool.eq_false_iff.mpr hmadd, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | addSubCarry w op rd rn rm =>
    dsimp only [fastEvalInstPartial] at h; dsimp only [execInstPure, execAddSubCarry]
    by_cases hp : ps.pstatePoison = true
    · simp only [hp, ↓reduceIte] at h; nomatch h
    · have hpF := Bool.eq_false_iff.mpr hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : (regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm)) = true
      · simp only [hc, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hc
        cases hfast : fastExecAddSubCarry w op rd rn rm ps.fs with
        | none => rw [hfast] at h; nomatch h
        | some fs' =>
          rw [hfast] at h; injection h with h; subst h
          have hfs' : fs' = (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (ps.fs.readReg w rn) (ps.fs.readReg w rm) (some ps.fs.pstate.c)).1)
              (evalAddSub w op (ps.fs.readReg w rn) (ps.fs.readReg w rm) (some ps.fs.pstate.c)).2).advancePC := by
            unfold fastExecAddSubCarry at hfast; injection hfast with hfast; exact hfast.symm
          subst hfs'
          have hxeq := readReg_eq_of_concForWidth hag hc.1
          have hyeq := readReg_eq_of_concForWidth hag hc.2
          have hp_eq := hag.pstate hpF
          rw [hxeq, hyeq, hp_eq]
          have h1 := agrees_writeReg_conc hag w rd (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).1
          have hopt := evalAddSub_flags_spec w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)
          have h2 := agrees_applyOptPState_exact h1 (sf := op.setsFlags)
            (optSh := (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2)
            (optRe := (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2)
            ⟨fun hs => by obtain ⟨p, hp⟩ := hopt.1 hs; exact ⟨p, hp, hp⟩,
             fun hns => ⟨hopt.2 hns, hopt.2 hns⟩⟩
          have h3 := agrees_advancePC h2
          let ps1 := { ps with fs := ps.fs.writeReg w rd (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).1 }.setGprTag rd .conc
          let ps2 : PartialFastState := {
            ps with
            fs := (applyOptPState (ps.fs.writeReg w rd (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).1)
                    (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2).advancePC
            pstatePoison := if op.setsFlags then false else ps.pstatePoison }
          have hswap : ({ ps1 with
              fs := (applyOptPState ps1.fs (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2).advancePC,
              pstatePoison := if op.setsFlags then false else ps1.pstatePoison }) =
              ps2.setGprTag rd .conc := by
            cases rd with
            | sp | xzr => rfl
            | gpr idx =>
              dsimp only [ps1, ps2]; unfold PartialFastState.setGprTag
              by_cases h31 : (idx == 31#5) = true
              · simp [h31]
              · simp [Bool.eq_false_iff.mpr h31, withForcedBinTree_eq]
          change ({ ps1 with
              fs := (applyOptPState ps1.fs (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2).advancePC,
              pstatePoison := if op.setsFlags then false else ps1.pstatePoison }).Agrees ρ _ at h3
          rw [hswap] at h3
          dsimp only [ps2] at h3; rw [hpF] at h3
          refine ⟨h3, ?_, ?_, ?_⟩
          · cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;>
              (dsimp only [CpuState.advancePC, CpuState.setPState]; rw [cpuState_writeReg_mem]; exact keepsFrozen_refl _)
          · cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;>
              (dsimp only [CpuState.advancePC, CpuState.setPState]; rw [cpuState_writeReg_mem]; exact guardedPreserved_refl _ _)
          · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, applyOptPState_mem, writeReg_mem]))
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | sysReg isRead sysreg rt =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    by_cases h1 : (sysreg == 0x5e82#15) = true
    · simp only [h1, ↓reduceIte] at h ⊢
      cases isRead with
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h
        rw [hag.tpidrEl0]
        refine ⟨agrees_writeReg64_advancePC_conc hag rt s.tpidrEl0, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
        · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
        · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hc : (ps.getGprTag rt != .conc) = true
        · simp only [hc, ↓reduceIte] at h; nomatch h
        · have hc' : ps.getGprTag rt = .conc := by
            have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
          simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          rw [readReg64_eq_of_conc hag hc']
          exact ⟨agrees_advancePC (agrees_setTpidrEl0 hag (s.readReg64 rt)), keepsFrozen_refl _,
            guardedPreserved_refl _ _, guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setTpidrEl0_mem])⟩
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : (sysreg == 0x5a10#15) = true
      · simp only [h2, ↓reduceIte] at h ⊢
        cases isRead with
        | true =>
          simp only [↓reduceIte] at h ⊢
          by_cases hp : ps.pstatePoison = true
          · simp only [hp, ↓reduceIte] at h; nomatch h
          · have hpF := Bool.eq_false_iff.mpr hp
            rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h
            unfold fastExecSysReg at h
            simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            rw [hag.pstate hpF]
            refine ⟨agrees_writeReg64_advancePC_conc hag rt _, ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hc : (ps.getGprTag rt != .conc) = true
          · simp only [hc, ↓reduceIte] at h; nomatch h
          · have hc' : ps.getGprTag rt = .conc := by
              have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
            simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
            unfold fastExecSysReg at h
            simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            rw [readReg64_eq_of_conc hag hc']
            exact ⟨agrees_advancePC (agrees_setPState hag _), keepsFrozen_refl _, guardedPreserved_refl _ _,
              guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setPState_mem])⟩
      · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h3 : (sysreg == 0x5a20#15) = true
        · simp only [h3, ↓reduceIte] at h ⊢
          cases isRead with
          | true =>
            simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h
            refine ⟨agrees_writeReg64_advancePC_conc hag rt 0#64, ?_, ?_, ?_⟩
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
            · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
            · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hbad : (ps.getGprTag rt != .conc || ps.fs.readReg64 rt != 0#64) = true
            · simp only [hbad, ↓reduceIte] at h; nomatch h
            · have hbf := Bool.eq_false_iff.mpr hbad
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbf
              have hz : (s.readReg64 rt == 0#64) = true := by
                rw [← readReg64_eq_of_conc hag hbf.1, hbf.2]; rfl
              simp only [hz, ↓reduceIte]
              exact ⟨agrees_advancePC hag, keepsFrozen_refl _, guardedPreserved_refl _ _,
                guardedStaticMapped_withFs' hgm (advancePC_mem _)⟩
        · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h4 : (sysreg == 0x5a21#15) = true
          · simp only [h4, ↓reduceIte] at h ⊢
            cases isRead with
            | true =>
              simp only [↓reduceIte] at h ⊢
              by_cases hf : ps.fpsrPoison = true
              · simp only [hf, ↓reduceIte] at h; nomatch h
              · have hfF := Bool.eq_false_iff.mpr hf
                rw [ite_eq_right_iff.mpr (fun ht => absurd ht hf)] at h
                injection h with h; subst h
                rw [hag.fpsr hfF]
                refine ⟨agrees_writeReg64_advancePC_conc hag rt _, ?_, ?_, ?_⟩
                · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
                · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
                · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hc : (ps.getGprTag rt != .conc) = true
              · simp only [hc, ↓reduceIte] at h; nomatch h
              · have hc' : ps.getGprTag rt = .conc := by
                  have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
                simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
                rw [readReg64_eq_of_conc hag hc']
                exact ⟨agrees_advancePC (agrees_setFpsr hag _), keepsFrozen_refl _, guardedPreserved_refl _ _,
                  guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, setFpsr_mem])⟩
          · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases h5 : (sysreg == 0x5807#15) = true
            · simp only [h5, ↓reduceIte] at h ⊢
              cases isRead with
              | true =>
                simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h
                refine ⟨agrees_writeReg64_advancePC_conc hag rt 4#64, ?_, ?_, ?_⟩
                · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact keepsFrozen_refl _
                · dsimp only [CpuState.advancePC]; rw [cpuState_writeReg64_mem]; exact guardedPreserved_refl _ _
                · exact guardedStaticMapped_setGprTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeReg64_mem]))
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; nomatch h
            · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  | system isHalt imm =>
    unfold fastEvalInstPartial at h; dsimp only [execInstPure]
    cases isHalt with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h
      by_cases hi1 : (imm == 1#16) = true
      · simp only [hi1, ↓reduceIte]
        exact ⟨agrees_setStatus hag _, keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (setStatus_mem _ _)⟩
      · simp only [Bool.eq_false_iff.mpr hi1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨agrees_setStatus hag _, keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_withFs' hgm (setStatus_mem _ _)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hi0 : (imm == 0#16) = true
      · exact absurd (by rw [eq_of_beq hi0]) hnsvc
      · simp only [Bool.eq_false_iff.mpr hi0, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
  -- Memory instructions: 1-line dispatch to `PartialEvalSoundInstMem`
  | ldr w sz signed rt addr => exact fastExecLdrPartial_sound hag hgm h
  | ldrLit w signed rt offset => exact fastExecLdrLitPartial_sound hag hgm h
  | str sz rt addr => exact fastExecStrPartial_sound hag hgm h
  | ldp w signed rt1 rt2 addr => exact fastExecLdpPartial_sound hag hgm h
  | stp w rt1 rt2 addr => exact fastExecStpPartial_sound hag hgm h
  | ldarStlr sz isLoad rn rt => exact fastExecLdarStlrPartial_sound hag hgm h
  | ldxr sz acq rn rt => exact fastExecLdxrPartial_sound hag hgm h
  | ldapr sz rn rt => exact fastExecLdaprPartial_sound hag hgm h
  | stxr sz rel rs rn rt => exact fastExecStxrPartial_sound hag hgm h
  | cas sz acq rel rs rn rt => exact fastExecCasPartial_sound hag hgm h
  | atomicRmw op sz acq rel rs rn rt => exact fastExecAtomicRmwPartial_sound hag hgm h
  | dcZva rn => exact fastExecDcZvaPartial_sound hag hgm h
  | ldrSimd sz vt addr => exact fastExecLdrSimdPartial_sound hag hgm h
  | ldrSimdLit sz vt offset => exact fastExecLdrSimdLitPartial_sound hag hgm h
  | strSimd sz vt addr => exact fastExecStrSimdPartial_sound hag hgm h
  | ldpSimd sz vt1 vt2 addr => exact fastExecLdpSimdPartial_sound hag hgm h
  | stpSimd sz vt1 vt2 addr => exact fastExecStpSimdPartial_sound hag hgm h
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact fastExecSimdLdSt1SinglePartial_sound hag hgm h
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact fastExecSimdLdSt1MultiPartial_sound hag hgm h
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact fastExecSimdLdStMultiPartial_sound hag hgm h
  | simdLd1r q size rn postIdx rm vt =>
    exact fastExecSimdLd1rPartial_sound hag hgm h
  -- Non-memory SIMD / FP / Crypto instructions
  | fmovGprVec sf ftype rmode opcode rn rd =>
    exact fastExecFmovGprVecPartial_sound hag hgm h
  | fpCompare ftype rm op rn opcode2 =>
    unfold fastEvalInstPartial at h
    set withZero := opcode2.getLsbD 3
    set needB := if ftype == 0b00#2 then 4 else 8
    by_cases hc : (vregTagLowBytesConc (ps.getVRegTag rn) needB &&
        (withZero || vregTagLowBytesConc (ps.getVRegTag rm) needB)) = true
    · have hc' := hc; dsimp only [withZero, needB] at hc'
      simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hfast : fastExecFpCompare ftype rm op rn opcode2 ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hcn, hcm⟩ := hc
        dsimp only [needB] at hcn hcm
        have hgs := fastExecFpCompare_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        by_cases h1 : (op == 0b00#2 && (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
            opcode2 == 0b10000#5 || opcode2 == 0b11000#5)) = true
        · simp only [h1, ↓reduceIte] at hgs ⊢
          by_cases hft0 : (ftype == 0b00#2) = true
          · simp only [hft0, ↓reduceIte] at hgs hcn hcm ⊢
            have hl : (fastStateToState ps.fs).readVReg32 rn = s.readVReg32 rn := readVReg32_eq_of_low4 hag hcn
            have hr : (if withZero then 0#32 else (fastStateToState ps.fs).readVReg32 rm) =
                (if withZero then 0#32 else s.readVReg32 rm) := by
              cases hwz : withZero
              · simp only [hwz, Bool.false_or] at hcm
                have hrm : (fastStateToState ps.fs).readVReg32 rm = s.readVReg32 rm := readVReg32_eq_of_low4 hag hcm
                simp [hwz, hrm]
              · simp
            dsimp only [withZero] at hr; rw [hl, hr] at hgs
            exact partial_of_ghost_setPState_orFpsr hag hgm hgs
          · simp only [Bool.eq_false_iff.mpr hft0, Bool.false_eq_true, ↓reduceIte] at hgs hcn hcm ⊢
            by_cases hft1 : (ftype == 0b01#2) = true
            · simp only [hft1, ↓reduceIte] at hgs ⊢
              have hl : (fastStateToState ps.fs).readVReg64 rn = s.readVReg64 rn := readVReg64_eq_of_low8 hag hcn
              have hr : (if withZero then 0#64 else (fastStateToState ps.fs).readVReg64 rm) =
                  (if withZero then 0#64 else s.readVReg64 rm) := by
                cases hwz : withZero
                · simp only [hwz, Bool.false_or] at hcm
                  have hrm : (fastStateToState ps.fs).readVReg64 rm = s.readVReg64 rm := readVReg64_eq_of_low8 hag hcm
                  simp [hwz, hrm]
                · simp
              dsimp only [withZero] at hr; rw [hl, hr] at hgs
              exact partial_of_ghost_setPState_orFpsr hag hgm hgs
            · unfold fastExecFpCompare at hfast
              simp only [h1, Bool.eq_false_iff.mpr hft0, Bool.eq_false_iff.mpr hft1, Bool.false_eq_true, ↓reduceIte] at hfast
              nomatch hfast
        · unfold fastExecFpCompare at hfast
          simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
    · have hcF := Bool.eq_false_iff.mpr hc; dsimp only [withZero, needB] at hcF
      simp only [hcF, Bool.not_false, ↓reduceIte] at h; nomatch h
  | simdImmShift q op immh immb opc rn rd =>
    exact fastExecSimdImmShiftPartial_sound hag hgm h
  | simdInsDup q op imm5 imm4 rn rd =>
    exact fastExecSimdInsDupPartial_sound hag hgm h
  | simdThreeSame q u size rm opcode rn rd =>
    exact fastExecSimdThreeSamePartial_sound hag hgm h
  | simdTwoRegMisc q u size opcode rn rd =>
    unfold fastEvalInstPartial at h
    set readsRd : Bool :=
      !(!u && opcode == 0b00000#5 && size != 0b11#2) &&
      !(u && opcode == 0b00000#5 && decide (size.toNat < 2)) &&
      !(!u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) &&
      !(u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) &&
      !(!u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) &&
      !(u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) &&
      !(!u && opcode == 0b01010#5 && !(size == 0b11#2 && !q)) &&
      !(u && opcode == 0b00101#5 && size == 0b00#2) &&
      !(!u && opcode == 0b00101#5 && size == 0b00#2)
    by_cases hc : (ps.getVRegTag rn == .conc && (!readsRd || ps.getVRegTag rd == .conc)) = true
    · have hc' := hc; dsimp only [readsRd] at hc'
      simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hfast : fastExecSimdTwoRegMisc q u size opcode rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hrn, hcd⟩ := hc
        have hrn_eq : (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn := readVReg128_eq_of_conc hag hrn
        have hgs := fastExecSimdTwoRegMisc_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        rw [hrn_eq] at hgs
        by_cases h1 : (!u && opcode == 0b00000#5 && size != 0b11#2) = true
        · simp only [h1, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
          by_cases h2 : (u && opcode == 0b00000#5 && decide (size.toNat < 2)) = true
          · simp only [h2, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            by_cases h3 : (!u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) = true
            · simp only [h3, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
            · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              by_cases h4 : (u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) = true
              · simp only [h4, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                by_cases h5 : (!u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) = true
                · simp only [h5, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                  by_cases h6 : (u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) = true
                  · simp only [h6, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                  · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                    by_cases h7 : (!u && opcode == 0b01010#5 && !(size == 0b11#2 && !q)) = true
                    · simp only [h7, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                    · simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                      by_cases h8 : (u && opcode == 0b00101#5 && size == 0b00#2) = true
                      · simp only [h8, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                      · simp only [Bool.eq_false_iff.mpr h8, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                        by_cases h9 : (!u && opcode == 0b00101#5 && size == 0b00#2) = true
                        · simp only [h9, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                        · simp only [Bool.eq_false_iff.mpr h9, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                          have hrr : readsRd = true := by
                            dsimp only [readsRd]
                            rw [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3,
                              Bool.eq_false_iff.mpr h4, Bool.eq_false_iff.mpr h5, Bool.eq_false_iff.mpr h6,
                              Bool.eq_false_iff.mpr h7, Bool.eq_false_iff.mpr h8, Bool.eq_false_iff.mpr h9]; rfl
                          have hrd : ps.getVRegTag rd = .conc := by
                            simp only [hrr, Bool.not_true, Bool.false_or, beq_iff_eq] at hcd; exact hcd
                          have hrd_eq : (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd :=
                            readVReg128_eq_of_conc hag hrd
                          rw [hrd_eq] at hgs
                          exact partial_of_ghost_applySimdSatResult hag hgm hrd_eq hgs
    · have hcF := Bool.eq_false_iff.mpr hc; dsimp only [readsRd] at hcF
      simp only [hcF, Bool.not_false, ↓reduceIte] at h; nomatch h
  | simdAcrossLanes q u size opcode rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rn != .conc) = true
    · simp only [hc, ↓reduceIte] at h; nomatch h
    · have hrn : ps.getVRegTag rn = .conc := by
        have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hfast : fastExecSimdAcrossLanes q u size opcode rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        have hgs := fastExecSimdAcrossLanes_sound (fastStateToState_agrees ps.fs) hfast
        have hrn_eq : (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn := readVReg128_eq_of_conc hag hrn
        dsimp only [execInstPure] at hgs ⊢; rw [hrn_eq] at hgs
        by_cases h1 : (u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2) = true
        · simp only [h1, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
          by_cases h2 : (opcode == 0b01100#5 || opcode == 0b11100#5 ||
              opcode == 0b01111#5 || opcode == 0b11111#5) = true
          · unfold fastExecSimdAcrossLanes at hfast; simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            by_cases h3 : ((size == 0b10#2 && !q) || size == 0b11#2) = true
            · unfold fastExecSimdAcrossLanes at hfast
              simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3, Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
            · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              by_cases h4 : (opcode == 0b00011#5 || (!u && opcode == 0b11011#5)) = true
              · simp only [h4, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                by_cases h5 : (opcode == 0b01010#5 || opcode == 0b11010#5) = true
                · simp only [h5, ↓reduceIte] at hgs ⊢; exact partial_of_ghost_writeVReg128_conc hag hgm hgs
                · unfold fastExecSimdAcrossLanes at hfast
                  simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3,
                    Bool.eq_false_iff.mpr h4, Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at hfast; nomatch hfast
  | simdPmull q is64 rm rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rn == .conc && ps.getVRegTag rm == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold fastExecSimdPmull at h; injection h with h; subst h
      dsimp only [execInstPure]
      rw [readVReg128_eq_of_conc hag hc.1, readVReg128_eq_of_conc hag hc.2]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | simdExt q rm imm4 rn rd =>
    exact fastExecSimdExtPartial_sound hag hgm h
  | simdTbl q rm len isTbx rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : ((ps.getVRegTag rm == .conc && fastEvalInstPartial.tblConc ps rn 0 (len.toNat + 1)) &&
        (!isTbx || ps.getVRegTag rd == .conc)) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hfast : fastExecSimdTbl q rm len isTbx rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hrm, htbl⟩, hcd⟩ := hc
        have hgs := fastExecSimdTbl_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        have hrm_eq : (fastStateToState ps.fs).readVReg128 rm = s.readVReg128 rm := readVReg128_eq_of_conc hag hrm
        have htbl_eq : ∀ idx, idx < 16 * (len.toNat + 1) →
            (fastStateToState ps.fs).readVReg128 (rn + BitVec.ofNat 5 (idx / 16)) =
            s.readVReg128 (rn + BitVec.ofNat 5 (idx / 16)) := fun idx hlt =>
          readVReg128_eq_of_conc hag (simd_tblConc_sound ps rn (len.toNat + 1) 0 htbl (idx / 16) (by omega) (by omega))
        change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
            (forIn (m := Id) [0:if q then 16 else 8] 0#128 fun i acc =>
              let idx := (((fastStateToState ps.fs).readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
              let b := if idx < 16 * (len.toNat + 1) then
                (((fastStateToState ps.fs).readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
                else if isTbx then (((fastStateToState ps.fs).readVReg128 rd) >>> (i * 8)) &&& 0xff#128 else 0#128
              pure (ForInStep.yield (acc ||| b <<< (i * 8)))).run).advancePC at hgs
        have hloop_eq :
            (forIn (m := Id) [0:if q then 16 else 8] 0#128 fun i acc =>
              let idx := (((fastStateToState ps.fs).readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
              let b := if idx < 16 * (len.toNat + 1) then
                (((fastStateToState ps.fs).readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
                else if isTbx then (((fastStateToState ps.fs).readVReg128 rd) >>> (i * 8)) &&& 0xff#128 else 0#128
              pure (ForInStep.yield (acc ||| b <<< (i * 8)))).run =
            (forIn (m := Id) [0:if q then 16 else 8] 0#128 fun i acc =>
              let idx := ((s.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
              let b := if idx < 16 * (len.toNat + 1) then
                ((s.readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
                else if isTbx then ((s.readVReg128 rd) >>> (i * 8)) &&& 0xff#128 else 0#128
              pure (ForInStep.yield (acc ||| b <<< (i * 8)))).run := by
          rw [hrm_eq]
          congr 1; apply congrArg (fun f => forIn (m := Id) [0:if q then 16 else 8] (0#128 : BitVec 128) f)
          funext i acc
          by_cases hlt : (((s.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat < 16 * (len.toNat + 1))
          · simp only [hlt, ↓reduceIte, htbl_eq _ hlt]
          · simp only [hlt, ↓reduceIte]
            cases isTbx with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hcd
              have hrd_eq : (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd := readVReg128_eq_of_conc hag hcd
              rw [hrd_eq]
        rw [hloop_eq] at hgs
        exact partial_of_ghost_writeVReg128_conc hag hgm hgs
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | simdPermute q size rm opcode rn rd =>
    dsimp only [fastEvalInstPartial] at h
    by_cases hc : (vregTagLowBytesConc (ps.getVRegTag rn) (if q then 16 else 8) &&
        vregTagLowBytesConc (ps.getVRegTag rm) (if q then 16 else 8)) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hfast : fastExecSimdPermute q size rm opcode rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hcn, hcm⟩ := hc
        have hgs := fastExecSimdPermute_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        have hlane_n : ∀ idx, ¬ (size == 0b11#2 && !q) → (idx + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) →
            getSimdLane ((fastStateToState ps.fs).readVReg128 rn) (8 <<< size.toNat) idx =
            getSimdLane (s.readVReg128 rn) (8 <<< size.toNat) idx := fun idx _ hb => by
          cases q with
          | true =>
            simp only [↓reduceIte] at hcn
            have heq : (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn :=
              bv128_eq_of_bytes_eq (vregTagLowBytesConc_eq (hag.vregs rn) (Nat.le_refl _) hcn)
            rw [heq]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcn hb
            exact getSimdLane_eq_of_truncate64 (readVReg64_eq_of_low8 hag hcn) hb
        have hlane_m : ∀ idx, ¬ (size == 0b11#2 && !q) → (idx + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) →
            getSimdLane ((fastStateToState ps.fs).readVReg128 rm) (8 <<< size.toNat) idx =
            getSimdLane (s.readVReg128 rm) (8 <<< size.toNat) idx := fun idx _ hb => by
          cases q with
          | true =>
            simp only [↓reduceIte] at hcm
            have heq : (fastStateToState ps.fs).readVReg128 rm = s.readVReg128 rm :=
              bv128_eq_of_bytes_eq (vregTagLowBytesConc_eq (hag.vregs rm) (Nat.le_refl _) hcm)
            rw [heq]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcm hb
            exact getSimdLane_eq_of_truncate64 (readVReg64_eq_of_low8 hag hcm) hb
        have hrange_eq : ∀ (n : Nat) (f1 f2 : Nat → BitVec 128 → BitVec 128),
            (∀ i < n, ∀ acc, f1 i acc = f2 i acc) →
            (forIn (m := Id) [0:n] 0#128 (fun i acc => pure (ForInStep.yield (f1 i acc)))).run =
            (forIn (m := Id) [0:n] 0#128 (fun i acc => pure (ForInStep.yield (f2 i acc)))).run := by
          intro n f1 f2 hf
          rw [← fastRangeLoop_eq_forIn, ← fastRangeLoop_eq_forIn]
          exact fastRangeLoop_congr 0 n 0#128 (fun i _ hi acc => hf i hi acc)
        have hsize4 : ∀ s : BitVec 2, s = 0#2 ∨ s = 1#2 ∨ s = 2#2 ∨ s = 3#2 := by decide
        by_cases h1 : ((opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
            !(size == 0b11#2 && !q)) = true
        · simp only [h1, ↓reduceIte] at hgs ⊢
          have hns3 : ¬ (size == 0b11#2 && !q) = true := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; simp [h1.2]
          have hbounds : ∀ i, i < ((if q then 128 else 64) / (8 <<< size.toNat)) / 2 →
              (2 * i + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) ∧
              (2 * i + 1 + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) ∧
              (i + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) ∧
              (((if q then 128 else 64) / (8 <<< size.toNat)) / 2 + i + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) := by
            intro i hi
            rcases hsize4 size with rfl | rfl | rfl | rfl <;> cases q <;>
              first
              | exact absurd (by decide) hns3
              | (simp only [↓reduceIte, Bool.false_eq_true,
                   show (8 <<< (0#2 : BitVec 2).toNat) = 8 from rfl,
                   show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl,
                   show (8 <<< (2#2 : BitVec 2).toNat) = 32 from rfl,
                   show (8 <<< (3#2 : BitVec 2).toNat) = 64 from rfl] at hi ⊢; omega)
          by_cases ha : (opcode == 0b001#3) = true
          · simp only [ha, ↓reduceIte] at hgs ⊢
            change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
              (forIn (m := Id) [0:((if q then 128 else 64) / (8 <<< size.toNat)) / 2] 0#128 fun i acc =>
                pure (ForInStep.yield (acc |||
                  getSimdLane ((fastStateToState ps.fs).readVReg128 rn) (8 <<< size.toNat) (2 * i) <<< (i * (8 <<< size.toNat)) |||
                  getSimdLane ((fastStateToState ps.fs).readVReg128 rm) (8 <<< size.toNat) (2 * i) <<<
                    ((((if q then 128 else 64) / (8 <<< size.toNat)) / 2 + i) * (8 <<< size.toNat))))).run).advancePC at hgs
            rw [hrange_eq _ _ _ (fun i hi acc => by
              rw [hlane_n (2 * i) hns3 (hbounds i hi).1, hlane_m (2 * i) hns3 (hbounds i hi).1])] at hgs
            exact partial_of_ghost_writeVReg128_conc hag hgm hgs
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
            by_cases hb : (opcode == 0b101#3) = true
            · simp only [hb, ↓reduceIte] at hgs ⊢
              change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
                (forIn (m := Id) [0:((if q then 128 else 64) / (8 <<< size.toNat)) / 2] 0#128 fun i acc =>
                  pure (ForInStep.yield (acc |||
                    getSimdLane ((fastStateToState ps.fs).readVReg128 rn) (8 <<< size.toNat) (2 * i + 1) <<< (i * (8 <<< size.toNat)) |||
                    getSimdLane ((fastStateToState ps.fs).readVReg128 rm) (8 <<< size.toNat) (2 * i + 1) <<<
                      ((((if q then 128 else 64) / (8 <<< size.toNat)) / 2 + i) * (8 <<< size.toNat))))).run).advancePC at hgs
              rw [hrange_eq _ _ _ (fun i hi acc => by
                rw [hlane_n (2 * i + 1) hns3 (hbounds i hi).2.1, hlane_m (2 * i + 1) hns3 (hbounds i hi).2.1])] at hgs
              exact partial_of_ghost_writeVReg128_conc hag hgm hgs
            · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
              by_cases hc' : (opcode == 0b011#3) = true
              · simp only [hc', ↓reduceIte] at hgs ⊢
                change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
                  (forIn (m := Id) [0:((if q then 128 else 64) / (8 <<< size.toNat)) / 2] 0#128 fun i acc =>
                    pure (ForInStep.yield (acc |||
                      getSimdLane ((fastStateToState ps.fs).readVReg128 rn) (8 <<< size.toNat) i <<< (2 * i * (8 <<< size.toNat)) |||
                      getSimdLane ((fastStateToState ps.fs).readVReg128 rm) (8 <<< size.toNat) i <<< ((2 * i + 1) * (8 <<< size.toNat))))).run).advancePC at hgs
                rw [hrange_eq _ _ _ (fun i hi acc => by
                  rw [hlane_n i hns3 (hbounds i hi).2.2.1, hlane_m i hns3 (hbounds i hi).2.2.1])] at hgs
                exact partial_of_ghost_writeVReg128_conc hag hgm hgs
              · simp only [Bool.eq_false_iff.mpr hc', Bool.false_eq_true, ↓reduceIte] at hgs ⊢
                change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
                  (forIn (m := Id) [0:((if q then 128 else 64) / (8 <<< size.toNat)) / 2] 0#128 fun i acc =>
                    pure (ForInStep.yield (acc |||
                      getSimdLane ((fastStateToState ps.fs).readVReg128 rn) (8 <<< size.toNat) (((if q then 128 else 64) / (8 <<< size.toNat)) / 2 + i) <<< (2 * i * (8 <<< size.toNat)) |||
                      getSimdLane ((fastStateToState ps.fs).readVReg128 rm) (8 <<< size.toNat) (((if q then 128 else 64) / (8 <<< size.toNat)) / 2 + i) <<< ((2 * i + 1) * (8 <<< size.toNat))))).run).advancePC at hgs
                rw [hrange_eq _ _ _ (fun i hi acc => by
                  rw [hlane_n _ hns3 (hbounds i hi).2.2.2, hlane_m _ hns3 (hbounds i hi).2.2.2])] at hgs
                exact partial_of_ghost_writeVReg128_conc hag hgm hgs
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hgs ⊢
          by_cases h2 : ((opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q)) = true
          · simp only [h2, ↓reduceIte] at hgs ⊢
            have hns3 : ¬ (size == 0b11#2 && !q) = true := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2; simp [h2.2]
            change fs'.Agrees (CpuState.writeVReg128 (fastStateToState ps.fs) rd
              (forIn (m := Id) [0:((if q then 128 else 64) / (8 <<< size.toNat)) / 2] 0#128 fun p acc =>
                pure (ForInStep.yield (acc |||
                  getSimdLane ((fastStateToState ps.fs).readVReg128 rn) (8 <<< size.toNat) (2 * p + (if opcode == 0b110#3 then 1 else 0)) <<< (2 * p * (8 <<< size.toNat)) |||
                  getSimdLane ((fastStateToState ps.fs).readVReg128 rm) (8 <<< size.toNat) (2 * p + (if opcode == 0b110#3 then 1 else 0)) <<< ((2 * p + 1) * (8 <<< size.toNat))))).run).advancePC at hgs
            rw [hrange_eq _ _ _ (fun p hp acc => by
              have hbp : (2 * p + (if opcode == 0b110#3 then 1 else 0) + 1) * (8 <<< size.toNat) ≤ (if q then 128 else 64) := by
                rcases hsize4 size with rfl | rfl | rfl | rfl <;> cases q <;>
                  first
                  | exact absurd (by decide) hns3
                  | (simp only [↓reduceIte, Bool.false_eq_true,
                       show (8 <<< (0#2 : BitVec 2).toNat) = 8 from rfl,
                       show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl,
                       show (8 <<< (2#2 : BitVec 2).toNat) = 32 from rfl,
                       show (8 <<< (3#2 : BitVec 2).toNat) = 64 from rfl] at hp ⊢; split <;> omega)
              rw [hlane_n _ hns3 hbp, hlane_m _ hns3 hbp])] at hgs
            exact partial_of_ghost_writeVReg128_conc hag hgm hgs
          · unfold fastExecSimdPermute at hfast
            simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hfast
            nomatch hfast
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | simdThreeDiff q u size rm opcode rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : ((ps.getVRegTag rn == .conc && ps.getVRegTag rm == .conc) && ps.getVRegTag rd == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold fastExecSimdThreeDiff at h
      by_cases hv : validSimdThreeDiff size opcode = true
      · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        dsimp only [execInstPure]; simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [readVReg128_eq_of_conc hag hc.1.1, readVReg128_eq_of_conc hag hc.1.2, readVReg128_eq_of_conc hag hc.2]
        exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
      · simp only [Bool.eq_false_iff.mpr hv, Bool.not_false, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | simdAddpScalar rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rn != .conc) = true
    · simp only [hc, ↓reduceIte] at h; nomatch h
    · have hrn : ps.getVRegTag rn = .conc := by
        have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      unfold fastExecSimdAddpScalar at h; injection h with h; subst h
      dsimp only [execInstPure]; rw [readVReg128_eq_of_conc hag hrn]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem]; rfl))⟩
  | simdDupScalar imm5 rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rn != .conc) = true
    · simp only [hc, ↓reduceIte] at h; nomatch h
    · have hrn : ps.getVRegTag rn = .conc := by
        have := Bool.eq_false_iff.mpr hc; simp only [bne_eq_false_iff_eq] at this; exact this
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
      unfold fastExecSimdDupScalar at h
      by_cases h0 : (imm5.extractLsb' 0 4 == 0#4) = true
      · simp only [h0, ↓reduceIte] at h; nomatch h
      · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        dsimp only [execInstPure]; simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
        rw [readVReg128_eq_of_conc hag hrn]
        exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
          guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
  | simdShlScalar shift rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : vregTagLowBytesConc (ps.getVRegTag rn) 8 = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      unfold fastExecSimdShlScalar at h; injection h with h; subst h
      dsimp only [execInstPure]; rw [readVReg64_eq_of_low8 hag hc]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem]; rfl))⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | aes op vd vn =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag vd == .conc && ps.getVRegTag vn == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hfast : fastExecAes op vd vn ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        have hgs := fastExecAes_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        have hvd_eq : (fastStateToState ps.fs).readVReg128 vd = s.readVReg128 vd := readVReg128_eq_of_conc hag hc.1
        have hvn_eq : (fastStateToState ps.fs).readVReg128 vn = s.readVReg128 vn := readVReg128_eq_of_conc hag hc.2
        rw [hvd_eq, hvn_eq] at hgs
        exact partial_of_ghost_writeVReg128_conc hag hgm hgs
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | cryptoSha2Reg opcode rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rn == .conc && ps.getVRegTag rd == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hfast : fastExecCryptoSha2Reg opcode rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        have hgs := fastExecCryptoSha2Reg_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        have hrn_eq : (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn := readVReg128_eq_of_conc hag hc.1
        have hrd_eq : (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd := readVReg128_eq_of_conc hag hc.2
        rw [hrn_eq, hrd_eq] at hgs
        exact partial_of_ghost_applySimdResult hag hgm hrd_eq hgs
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | cryptoSha3Reg opcode rm rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : ((ps.getVRegTag rm == .conc && ps.getVRegTag rn == .conc) && ps.getVRegTag rd == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hfast : fastExecCryptoSha3Reg opcode rm rn rd ps.fs with
      | none => rw [hfast] at h; nomatch h
      | some fs' =>
        rw [hfast] at h; injection h with h; subst h
        have hgs := fastExecCryptoSha3Reg_sound (fastStateToState_agrees ps.fs) hfast
        dsimp only [execInstPure] at hgs ⊢
        have hrm_eq : (fastStateToState ps.fs).readVReg128 rm = s.readVReg128 rm := readVReg128_eq_of_conc hag hc.1.1
        have hrn_eq : (fastStateToState ps.fs).readVReg128 rn = s.readVReg128 rn := readVReg128_eq_of_conc hag hc.1.2
        have hrd_eq : (fastStateToState ps.fs).readVReg128 rd = s.readVReg128 rd := readVReg128_eq_of_conc hag hc.2
        rw [hrm_eq, hrn_eq, hrd_eq] at hgs
        exact partial_of_ghost_applySimdResult hag hgm hrd_eq hgs
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | cryptoSha512Reg2 rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rn == .conc && ps.getVRegTag rd == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold fastExecCryptoSha512Reg2 at h; injection h with h; subst h
      dsimp only [execInstPure]
      rw [readVReg128_eq_of_conc hag hc.1, readVReg128_eq_of_conc hag hc.2]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | cryptoSha512Reg3 opcode rm rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : ((ps.getVRegTag rm == .conc && ps.getVRegTag rn == .conc) && ps.getVRegTag rd == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold fastExecCryptoSha512Reg3 at h; injection h with h; subst h
      dsimp only [execInstPure]
      rw [readVReg128_eq_of_conc hag hc.1.1, readVReg128_eq_of_conc hag hc.1.2, readVReg128_eq_of_conc hag hc.2]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | cryptoSha3FourReg isBcax rm ra rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : ((ps.getVRegTag rm == .conc && ps.getVRegTag ra == .conc) && ps.getVRegTag rn == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold fastExecCryptoSha3FourReg at h; injection h with h; subst h
      dsimp only [execInstPure]
      rw [readVReg128_eq_of_conc hag hc.1.1, readVReg128_eq_of_conc hag hc.1.2, readVReg128_eq_of_conc hag hc.2]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | cryptoXar rm imm6 rn rd =>
    unfold fastEvalInstPartial at h
    by_cases hc : (ps.getVRegTag rm == .conc && ps.getVRegTag rn == .conc) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold fastExecCryptoXar at h; injection h with h; subst h
      dsimp only [execInstPure]
      rw [readVReg128_eq_of_conc hag hc.1, readVReg128_eq_of_conc hag hc.2]
      exact ⟨agrees_writeVReg128_advancePC_conc hag rd _, keepsFrozen_refl _, guardedPreserved_refl _ _,
        guardedStaticMapped_setVRegTag' _ _ (guardedStaticMapped_withFs' hgm (by rw [advancePC_mem, writeVReg128_mem]))⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h; nomatch h
  | _ => nomatch h

private theorem applyPartialWriteback_guardedStatic (ps : PartialFastState)
    (wb : PartialWriteback) :
    (PartialEvalCore.applyPartialWriteback ps wb).guardedStatic = ps.guardedStatic := by
  cases wb with
  | none => rfl
  | some p => rcases p with ⟨r, v, t⟩; exact setGprTag_guardedStatic _ r t

private theorem setGprTagChecked_guardedStatic {ps ps' : PartialFastState} {r : Reg} {t : RegTag}
    (h : setGprTagChecked ps r t = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  obtain ⟨rfl, _⟩ := setGprTagChecked_elim h
  exact setGprTag_guardedStatic ps r t

private theorem applySimdPostIdx_guardedStatic {ps ps' : PartialFastState}
    {rn : Reg} {ra : ResolvedAddr} {postIdx : Bool} {rm : BitVec 5} {total : Nat}
    (h : PartialEvalCore.applySimdPostIdx ps rn ra postIdx rm total = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  unfold PartialEvalCore.applySimdPostIdx at h
  dsimp only at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · nomatch h
    · cases ra with
      | static _ => injection h with h; subst h; exact setGprTag_guardedStatic _ _ _
      | rel _ _ _ =>
        dsimp only at h
        split at h
        · nomatch h
        · injection h with h; subst h; exact setGprTag_guardedStatic _ _ _

private theorem simdLoadRegTags_guardedStatic (sz : SimdMemSize) (mt : BinTree LineTag)
    (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (ps : PartialFastState) :
    (PartialEvalCore.simdLoadRegTags sz mt n vt ea ps).guardedStatic = ps.guardedStatic := by
  induction n generalizing vt ea ps with
  | zero => rfl
  | succ k ih =>
    unfold PartialEvalCore.simdLoadRegTags
    rw [ih]; exact setVRegTag_guardedStatic ps vt _

private theorem of_none_some {α : Type} {x : α} {P : Prop} : (none : Option α) = some x → P :=
  fun h => nomatch h

private theorem of_ite_some {α : Type} {c : Prop} [Decidable c] {a b : Option α} {x : α} {P : Prop}
    (ha : a = some x → P) (hb : b = some x → P) : (if c then a else b) = some x → P := by
  intro h; by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact ha h
  · exact hb h

private theorem fastExecOpenatPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecOpenatPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  unfold fastExecOpenatPartial at h; revert h
  with_reducible apply of_ite_some; · exact of_none_some
  intro h; extract_lets dfd flags hasCreat mode at h; revert h
  with_reducible apply of_ite_some; · exact of_none_some
  intro h
  cases h1 : FastSyscalls.fastCheckOpenFlags flags with
  | some v =>
    rw [h1] at h; dsimp -zeta only at h
    cases h2 : FastSyscalls.fastApplyOpenVerdict ps.fs v with
    | none => rw [h2] at h; nomatch h
    | some fs' => rw [h2] at h; dsimp -zeta only at h; injection h with h; subst h; exact setGprTag_guardedStatic _ _ _
  | none =>
    rw [h1] at h; dsimp -zeta only at h
    cases h2 : ps.resolvePtr Reg.x1 1 with
    | none => rw [h2] at h; nomatch h
    | some ra =>
      rw [h2] at h; dsimp -zeta only at h
      cases h3 : readCStringAuxPartial ps ra 0 PATH_MAX [] with
      | none => rw [h3] at h; nomatch h
      | some res =>
        rw [h3] at h
        cases res with
        | trap _ => dsimp -zeta only at h; nomatch h
        | errno _ =>
          dsimp -zeta only at h
          cases h4 : FastSyscalls.fastAllocFd ps.fs.fs with
          | none => rw [h4] at h; dsimp -zeta only at h; rw [← Option.some.inj h]; exact setGprTag_guardedStatic _ _ _
          | some _ => rw [h4] at h; dsimp -zeta only at h; rw [← Option.some.inj h]; exact setGprTag_guardedStatic _ _ _
        | ok rawPath =>
          dsimp -zeta only at h
          cases h4 : FastSyscalls.fastApplyOpenVerdict ps.fs
              (FastSyscalls.fastOpenatPure ps.fs.fs dfd rawPath flags mode) with
          | none => rw [h4] at h; nomatch h
          | some fs' => rw [h4] at h; dsimp -zeta only at h; injection h with h; subst h; exact setGprTag_guardedStatic _ _ _

private theorem fastExecReadPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecReadPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecReadPartial] at h
  cases hfd : ps.fs.fs.getFd (BitVec.zeroExtend 64 (ps.fs.readReg32 Reg.x0)) <;>
    cases hra : ps.resolvePtr Reg.x1 (ps.fs.readReg64 Reg.x2).toNat with
    | none =>
      rw [hfd, hra] at h; dsimp only at h; revert h
      repeat (first
        | apply of_ite_some
        | exact of_none_some
        | (intro h; injection h with h; subst h; exact setGprTag_guardedStatic _ _ _))
    | some ra =>
      rw [hfd, hra] at h
      cases ra <;> (
        dsimp only at h; revert h
        repeat (first
          | apply of_ite_some
          | exact of_none_some
          | (intro h; injection h with h; subst h; exact setGprTag_guardedStatic _ _ _)))

private theorem fastExecWritePartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecWritePartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecWritePartial] at h
  cases hfd : ps.fs.fs.getFd (BitVec.zeroExtend 64 (ps.fs.readReg32 Reg.x0)) <;>
    cases hra : ps.resolvePtr Reg.x1 (ps.fs.readReg64 Reg.x2).toNat with
    | none =>
      rw [hfd, hra] at h; dsimp only at h; revert h
      repeat (first
        | apply of_ite_some
        | exact of_none_some
        | (intro h; injection h with h; subst h; exact setGprTag_guardedStatic _ _ _))
    | some ra =>
      rw [hfd, hra] at h
      cases ra <;> (
        dsimp only at h; revert h
        repeat (first
          | apply of_ite_some
          | exact of_none_some
          | (intro h; injection h with h; subst h; exact setGprTag_guardedStatic _ _ _)))

private theorem fastExecFstatPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecFstatPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecFstatPartial] at h
  repeat (first
    | contradiction
    | (injection h with h; subst h; exact setGprTag_guardedStatic _ _ _)
    | split at h)

private theorem fastExecFutexPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecFutexPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecFutexPartial] at h
  repeat (first
    | contradiction
    | (injection h with h; subst h; exact setGprTag_guardedStatic _ _ _)
    | split at h)

private theorem fastExecBrkPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecBrkPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecBrkPartial] at h; revert h
  repeat (first
    | apply of_ite_some
    | exact of_none_some
    | (intro h; injection h with h; subst h; first | exact setGprTag_guardedStatic _ _ _ | rfl))

private theorem fastExecMunmapPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecMunmapPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecMunmapPartial] at h
  repeat (first
    | contradiction
    | (injection h with h; subst h; exact setGprTag_guardedStatic _ _ _)
    | split at h)

private theorem fastExecMmapPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecMmapPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecMmapPartial] at h; revert h
  repeat (first
    | apply of_ite_some
    | exact of_none_some
    | (intro h; injection h with h; subst h; first | exact setGprTag_guardedStatic _ _ _ | rfl))

private theorem fastExecMprotectPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecMprotectPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecMprotectPartial] at h
  repeat (first
    | contradiction
    | (injection h with h; subst h; exact setGprTag_guardedStatic _ _ _)
    | split at h)

private theorem fastExecSyscallPartial_guardedStatic {ps ps' : PartialFastState}
    (h : fastExecSyscallPartial ps = some ps') : ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecSyscallPartial] at h
  cases hfc : FastSyscalls.fastExecFcntl ps.fs <;> cases hcl : FastSyscalls.fastExecClose ps.fs <;> (
    rw [hfc, hcl] at h; dsimp only at h
    revert h
    repeat (first
      | with_reducible exact fastExecOpenatPartial_guardedStatic
      | with_reducible exact fastExecReadPartial_guardedStatic
      | with_reducible exact fastExecWritePartial_guardedStatic
      | with_reducible exact fastExecFstatPartial_guardedStatic
      | with_reducible exact fastExecFutexPartial_guardedStatic
      | with_reducible exact fastExecBrkPartial_guardedStatic
      | with_reducible exact fastExecMunmapPartial_guardedStatic
      | with_reducible exact fastExecMmapPartial_guardedStatic
      | with_reducible exact fastExecMprotectPartial_guardedStatic
      | with_reducible apply of_ite_some
      | exact of_none_some
      | (intro h; injection h with h; subst h; first | exact setGprTag_guardedStatic _ _ _ | rfl)))

private theorem fastExecSimdLdSt1SinglePartial_guardedStatic
    {isLoad q postIdx sBit : Bool} {rm vt : BitVec 5} {opcode : BitVec 3} {size : BitVec 2}
    {rn : Reg} {ps ps' : PartialFastState}
    (h : fastExecSimdLdSt1SinglePartial isLoad q postIdx rm opcode sBit size rn vt ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  unfold fastExecSimdLdSt1SinglePartial at h; revert h
  with_reducible apply of_ite_some; · exact of_none_some
  with_reducible apply of_ite_some; · exact of_none_some
  intro h; extract_lets opcHi msz idx byteOff at h
  cases hra : ps.resolvePtr rn msz.bytes with
  | none => rw [hra] at h; nomatch h
  | some ra =>
    rw [hra] at h; dsimp -zeta only at h
    extract_lets shEa at h; revert h
    with_reducible apply of_ite_some
    · with_reducible apply of_ite_some
      · exact of_none_some
      · intro h; rw [applySimdPostIdx_guardedStatic h]; exact setVRegTag_guardedStatic _ _ _
    · with_reducible apply of_ite_some
      · exact of_none_some
      · with_reducible apply of_ite_some
        · exact of_none_some
        · intro h; rw [applySimdPostIdx_guardedStatic h]

private theorem fastExecSimdLdSt1MultiPartial_guardedStatic
    {isLoad q postIdx : Bool} {nregs : Nat} {rn : Reg} {rm vt : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdLdSt1MultiPartial isLoad q nregs rn postIdx rm vt ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  unfold fastExecSimdLdSt1MultiPartial at h; revert h
  with_reducible apply of_ite_some; · exact of_none_some
  intro h; extract_lets sz total at h
  cases hra : ps.resolvePtr rn total with
  | none => rw [hra] at h; nomatch h
  | some ra =>
    rw [hra] at h; dsimp -zeta only at h
    extract_lets shEa at h; revert h
    with_reducible apply of_ite_some
    · with_reducible apply of_ite_some
      · exact of_none_some
      · intro h; rw [applySimdPostIdx_guardedStatic h]; exact simdLoadRegTags_guardedStatic _ _ _ _ _ _
    · with_reducible apply of_ite_some
      · exact of_none_some
      · with_reducible apply of_ite_some
        · exact of_none_some
        · intro h; rw [applySimdPostIdx_guardedStatic h]

private theorem fastExecSimdLdStMultiPartial_guardedStatic
    {isLoad q postIdx : Bool} {size : BitVec 2} {selem : Nat} {rn : Reg} {rm vt : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdLdStMultiPartial isLoad q size selem rn postIdx rm vt ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  have hvr_ite : ∀ (c : Prop) [Decidable c] (p : PartialFastState) (v : BitVec 5) (t : VRegTag),
      (if c then p.setVRegTag v t else p).guardedStatic = p.guardedStatic := by
    intro c _ p v t; split
    · exact setVRegTag_guardedStatic p v t
    · rfl
  unfold fastExecSimdLdStMultiPartial at h; revert h
  with_reducible apply of_ite_some; · exact of_none_some
  with_reducible apply of_ite_some; · exact of_none_some
  intro h; extract_lets sz step total at h
  cases hra : ps.resolvePtr rn total with
  | none => rw [hra] at h; nomatch h
  | some ra =>
    rw [hra] at h; dsimp -zeta only at h
    extract_lets shEa at h; revert h
    with_reducible apply of_ite_some
    · with_reducible apply of_ite_some
      · exact of_none_some
      · with_reducible apply of_ite_some
        · exact of_none_some
        · intro h; rw [applySimdPostIdx_guardedStatic h, hvr_ite, hvr_ite, setVRegTag_guardedStatic, setVRegTag_guardedStatic]
    · with_reducible apply of_ite_some
      · exact of_none_some
      · with_reducible apply of_ite_some
        · exact of_none_some
        · with_reducible apply of_ite_some
          · exact of_none_some
          · intro h; rw [applySimdPostIdx_guardedStatic h]

private theorem fastExecSimdLd1rPartial_guardedStatic
    {q postIdx : Bool} {size : BitVec 2} {rn : Reg} {rm vt : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdLd1rPartial q size rn postIdx rm vt ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecSimdLd1rPartial] at h
  repeat (first
    | contradiction
    | (rw [applySimdPostIdx_guardedStatic h]; exact setVRegTag_guardedStatic _ _ _)
    | split at h)

private theorem fastExecFmovGprVecPartial_guardedStatic
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecFmovGprVecPartial sf ftype rmode opcode rn rd ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecFmovGprVecPartial] at h
  repeat (first | contradiction | (injection h with h; subst h; first | exact setGprTag_guardedStatic _ _ _ | exact setVRegTag_guardedStatic _ _ _ | rfl) | split at h)

private theorem fastExecSimdImmShiftPartial_guardedStatic
    {q op : Bool} {immh : BitVec 4} {immb : BitVec 3} {opc rn rd : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdImmShiftPartial q op immh immb opc rn rd ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecSimdImmShiftPartial] at h
  repeat (first | contradiction | (injection h with h; subst h; exact setVRegTag_guardedStatic _ _ _) | split at h)

private theorem fastExecSimdInsDupPartial_guardedStatic
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdInsDupPartial q op imm5 imm4 rn rd ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  unfold fastExecSimdInsDupPartial at h
  cases hfs : fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
  | none =>
    rw [hfs] at h; revert h
    with_reducible apply of_ite_some; · exact of_none_some
    intro h; extract_lets at h; dsimp -zeta only at h; revert h
    repeat (first | with_reducible apply of_ite_some | exact of_none_some)
  | some fs' =>
    rw [hfs] at h; revert h
    with_reducible apply of_ite_some; · exact of_none_some
    intro h; extract_lets at h; dsimp -zeta only at h; revert h
    repeat (first
      | with_reducible apply of_ite_some
      | exact of_none_some
      | (intro h; rw [← Option.some.inj h]; first | exact setVRegTag_guardedStatic _ _ _ | exact setGprTag_guardedStatic _ _ _))

private theorem fastExecSimdThreeSamePartial_guardedStatic
    {q u : Bool} {size : BitVec 2} {rm opcode rn rd : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdThreeSamePartial q u size rm opcode rn rd ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecSimdThreeSamePartial] at h
  repeat (first | contradiction | (injection h with h; subst h; exact setVRegTag_guardedStatic _ _ _) | split at h)

private theorem fastExecSimdExtPartial_guardedStatic
    {q : Bool} {rm : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    {ps ps' : PartialFastState}
    (h : fastExecSimdExtPartial q rm imm4 rn rd ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  dsimp only [fastExecSimdExtPartial] at h
  repeat (first | contradiction | (injection h with h; subst h; exact setVRegTag_guardedStatic _ _ _) | split at h)

/-- Every instruction evaluated by `fastEvalInstPartial` (including memory ops and syscalls)
leaves `guardedStatic` unchanged. -/
theorem fastEvalInstPartial_guardedStatic {inst : Arm64.Instr} {ps ps' : PartialFastState}
    (h : fastEvalInstPartial inst ps = some ps') :
    ps'.guardedStatic = ps.guardedStatic := by
  have hmem_wb : ∀ (p : PartialFastState) (r : Reg) (t : RegTag), (p.setGprTag r t).guardedStatic = p.guardedStatic :=
    setGprTag_guardedStatic
  have hvr : ∀ (p : PartialFastState) (v : BitVec 5) (t : VRegTag), (p.setVRegTag v t).guardedStatic = p.guardedStatic :=
    setVRegTag_guardedStatic
  cases inst with
  | nop | hint _ | prfm _ _ | prfmLit _ _ | barrier _ _ | b _ =>
    dsimp only [fastEvalInstPartial] at h; injection h with h; subst h; rfl
  | bl _ | adr _ _ _ =>
    dsimp only [fastEvalInstPartial] at h; injection h with h; subst h; exact hmem_wb _ _ _
  | bCond _ _ | br _ | ret _ | blr _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
    dsimp only [fastEvalInstPartial] at h
    repeat (first | contradiction | (injection h with h; subst h; first | exact hmem_wb _ _ _ | rfl) | split at h)
  | moveWide _ _ _ _ _ | addSubImm _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _
  | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _ | bitfield _ _ _ _ _ _ | extr _ _ _ _ _
  | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ | condSelect _ _ _ _ _ _
  | dataProc1 _ _ _ _ | dataProc2 _ _ _ _ _ | dataProc3 _ _ _ _ _ _ | addSubCarry _ _ _ _ _
  | sysReg _ _ _ =>
    dsimp only [fastEvalInstPartial] at h
    repeat (first
      | contradiction
      | (have hgs := setGprTagChecked_guardedStatic h; exact hgs)
      | (injection h with h; subst h; first | exact hmem_wb _ _ _ | rfl)
      | split at h)
  | system _ _ =>
    dsimp only [fastEvalInstPartial] at h; revert h
    apply of_ite_some
    · intro h; injection h with h; subst h; rfl
    · apply of_ite_some
      · exact fastExecSyscallPartial_guardedStatic
      · exact of_none_some
  | ldr _ _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdrPartial] at h
    repeat (first
      | contradiction
      | (have hgs := setGprTagChecked_guardedStatic h; rw [hgs]; exact applyPartialWriteback_guardedStatic _ _)
      | (injection h with h; subst h; rw [hmem_wb]; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | ldrLit _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdrLitPartial] at h
    repeat (first
      | contradiction
      | (have hgs := setGprTagChecked_guardedStatic h; exact hgs)
      | (injection h with h; subst h; exact hmem_wb _ _ _)
      | split at h)
  | str _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecStrPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | ldp _ _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdpPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; rw [hmem_wb, hmem_wb]; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | stp _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecStpPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | ldarStlr _ _ _ _ | ldxr _ _ _ _ | ldapr _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdarStlrPartial] at h
    repeat (first
      | contradiction
      | (have hgs := setGprTagChecked_guardedStatic h; exact hgs)
      | (injection h with h; subst h; first | exact hmem_wb _ _ _ | rfl)
      | split at h)
  | stxr _ _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecStxrPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; exact hmem_wb _ _ _)
      | split at h)
  | cas sz _ _ _ rn _ =>
    dsimp only [fastEvalInstPartial, fastExecCasPartial] at h
    cases hra : ps.resolvePtr rn sz.bytes with
    | none =>
      rw [hra] at h; dsimp only at h; revert h
      apply of_ite_some <;> exact of_none_some
    | some _ =>
      rw [hra] at h; dsimp only at h; revert h
      repeat (first
        | apply of_ite_some
        | exact of_none_some
        | (intro h; injection h with h; subst h; exact hmem_wb _ _ _))
  | atomicRmw _ _ _ _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecAtomicRmwPartial] at h
    repeat (first
      | contradiction
      | (have hgs := setGprTagChecked_guardedStatic h; exact hgs)
      | (injection h with h; subst h; exact hmem_wb _ _ _)
      | split at h)
  | dcZva _ =>
    dsimp only [fastEvalInstPartial, fastExecDcZvaPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; rfl)
      | split at h)
  | ldrSimd _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdrSimdPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; rw [hvr]; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | ldrSimdLit _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdrSimdLitPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; exact hvr _ _ _)
      | split at h)
  | strSimd _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecStrSimdPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | ldpSimd _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecLdpSimdPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; rw [hvr, hvr]; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | stpSimd _ _ _ _ =>
    dsimp only [fastEvalInstPartial, fastExecStpSimdPartial] at h
    repeat (first
      | contradiction
      | (injection h with h; subst h; exact applyPartialWriteback_guardedStatic _ _)
      | split at h)
  | simdLdSt1Single _ _ _ _ _ _ _ _ _ => exact fastExecSimdLdSt1SinglePartial_guardedStatic h
  | simdLdSt1Multi _ _ _ _ _ _ _ _ => exact fastExecSimdLdSt1MultiPartial_guardedStatic h
  | simdLdStMulti _ _ _ _ _ _ _ _ => exact fastExecSimdLdStMultiPartial_guardedStatic h
  | simdLd1r _ _ _ _ _ _ => exact fastExecSimdLd1rPartial_guardedStatic h
  | fmovGprVec _ _ _ _ _ _ => exact fastExecFmovGprVecPartial_guardedStatic h
  | fpCompare _ _ _ _ _ =>
    dsimp only [fastEvalInstPartial] at h
    repeat (first | contradiction | (injection h with h; subst h; rfl) | split at h)
  | simdImmShift _ _ _ _ _ _ _ => exact fastExecSimdImmShiftPartial_guardedStatic h
  | simdInsDup _ _ _ _ _ _ => exact fastExecSimdInsDupPartial_guardedStatic h
  | simdThreeSame _ _ _ _ _ _ _ => exact fastExecSimdThreeSamePartial_guardedStatic h
  | simdExt _ _ _ _ _ => exact fastExecSimdExtPartial_guardedStatic h
  | simdTwoRegMisc _ _ _ _ _ _ | simdAcrossLanes _ _ _ _ _ _ | simdPmull _ _ _ _ _
  | simdTbl _ _ _ _ _ _ | simdPermute _ _ _ _ _ _ | simdThreeDiff _ _ _ _ _ _ _
  | simdAddpScalar _ _ | simdDupScalar _ _ _ | simdShlScalar _ _ _
  | aes _ _ _ | cryptoSha2Reg _ _ _ | cryptoSha3Reg _ _ _ _
  | cryptoSha512Reg2 _ _ | cryptoSha512Reg3 _ _ _ _ | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _ =>
    dsimp only [fastEvalInstPartial] at h; revert h
    with_reducible apply of_ite_some; · exact of_none_some
    intro h; split at h
    · rw [← Option.some.inj h]; exact hvr _ _ _
    · nomatch h
  | _ => dsimp only [fastEvalInstPartial] at h; nomatch h

/-- Top-level single-instruction relational soundness of `fastEvalInstPartial` against
`Arm64.Step prog`: proves progress (`∃ s', Step prog s s'`) and universal preservation across
every post-state (deterministic for pure instructions, universally quantified over every
demonic `ValidMmapAddr` choice for `SYS_mmap`). -/
theorem fastEvalInstPartial_step_sound {prog : Arm64.Program}
    (hsvc : prog.svc = Arm64.Syscall.standard)
    {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {s : State} {inst : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hag : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    (h : fastEvalInstPartial inst ps = some ps') :
    (∃ s', Step prog s s') ∧
    (∀ s', Step prog s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧
            s.mem.KeepsFrozen s'.mem ∧
            GuardedPreserved ps.guardedStatic s.mem s'.mem ∧
            GuardedStaticMapped ps' ∧
            ps'.guardedStatic = ps.guardedStatic) := by
  have hgs_eq := fastEvalInstPartial_guardedStatic h
  by_cases hisvc : inst = .system false 0#16
  · subst hisvc
    have hsys : fastExecSyscallPartial ps = some ps' := by
      dsimp only [fastEvalInstPartial] at h
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
      exact h
    obtain ⟨⟨s0', hs0'⟩, hall⟩ := fastExecSyscallPartial_sound hag hgm hsys
    refine ⟨⟨s0', Step.exec_svc hrun hfetch (hsvc ▸ hs0')⟩, ?_⟩
    intro s' hstep
    cases hstep with
    | exec _ hf' hnsvc =>
      rw [hfetch] at hf'; injection hf' with hf'; exact absurd hf'.symm hnsvc
    | exec_svc _ _ hrel =>
      rw [hsvc] at hrel
      obtain ⟨ρ', h1, h2, h3, h4⟩ := hall s' hrel
      exact ⟨ρ', h1, h2, h3, h4, hgs_eq⟩
    | halt_unmapped _ hf' =>
      rw [hfetch] at hf'; cases hf'
  · obtain ⟨h1, h2, h3, h4⟩ := fastEvalInstPartial_pure_sound hag hgm hisvc h
    refine ⟨⟨execInstPure inst s, Step.exec hrun hfetch hisvc⟩, ?_⟩
    intro s' hstep
    cases hstep with
    | exec _ hf' _ =>
      rw [hfetch] at hf'; injection hf' with hf'; subst hf'
      exact ⟨ρ, h1, h2, h3, h4, hgs_eq⟩
    | exec_svc _ hf' _ =>
      rw [hfetch] at hf'; injection hf' with hf'; exact absurd hf' hisvc
    | halt_unmapped _ hf' =>
      rw [hfetch] at hf'; cases hf'

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundInst
