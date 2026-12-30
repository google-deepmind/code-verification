/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Origin.StepDefs
public import ProofLib.Arm64.Origin.StepSoundHelpers

/-!
# FP, AdvSIMD, & Crypto Base-Origin Soundness (`ProofLib.Arm64.Origin.StepSoundSimd`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
  Imported **privately** by `ProofLib.Arm64.Origin.StepSound` and never re-exported.
- **Purpose**: Proves single-instruction origin soundness for pure FP, AdvSIMD, and crypto
  instructions using top-level `CpuState` combinators so inner `BitVec` branches are never split.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64

abbrev StepGoal {OsExt VmExt : Type} [VmMeta VmExt]
    (policy : WritePolicy) (s0 s : CpuState OsExt VmExt) (codeBase : BitVec 64)
    (eff : InstrEffect) (s' : CpuState OsExt VmExt) : Prop :=
  MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
  MemPermsAgree s.mem s'.mem ∧
  (s'.status = .Running → StepPostRel s0 codeBase s s' eff)

private theorem ok_ite {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s s1 s2 : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {eff : InstrEffect} {c : Prop} [Decidable c]
    (h1 : c → StepGoal policy s0 s codeBase eff s1)
    (h2 : ¬ c → StepGoal policy s0 s codeBase eff s2) :
    StepGoal policy s0 s codeBase eff (if c then s1 else s2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

private theorem ok_exc {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {eff : InstrEffect} (msg : String) :
    StepGoal policy s0 s codeBase eff { s with status := .Exception msg } :=
  noMem_ok rfl (fun h => by cases h)

private theorem ok_setStatus_exc {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {eff : InstrEffect} (msg : String) :
    StepGoal policy s0 s codeBase eff (s.setStatus (.Exception msg)) :=
  noMem_ok rfl (fun h => by cases h)

private theorem ok_writeVReg128 {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 128) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (s.writeVReg128 rd v).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_writeVReg64 {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 64) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (s.writeVReg64 rd v).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_writeVReg32 {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (s.writeVReg32 rd v).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_writeVReg128_orFpsr {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 128) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough abs) ((s.writeVReg128 rd v).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_writeVReg64_orFpsr {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 64) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough abs) ((s.writeVReg64 rd v).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_writeVReg32_orFpsr {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 32) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough abs) ((s.writeVReg32 rd v).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_writeVReg16_orFpsr {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg) (v : BitVec 16) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough abs) ((s.writeVReg16 rd v).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

private theorem ok_applySimdResult {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg)
    (r : Except String (BitVec 128)) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (applySimdResult s rd r) := by
  cases r with
  | error msg => exact ok_exc msg
  | ok res => exact ok_writeVReg128 hrel rd res

private theorem ok_applySimdSat {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : VReg)
    (r : Except String (BitVec 128)) (sat : Option (BitVec 32)) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (applySimdSatResult s rd r sat) := by
  cases r with
  | error msg => exact ok_exc msg
  | ok res =>
    cases sat with
    | none => exact ok_writeVReg128 hrel rd res
    | some fl => exact ok_writeVReg128_orFpsr hrel rd res fl

private theorem ok_writeReg64_top {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : Reg) (v : BitVec 64) :
    StepGoal policy s0 s codeBase (.fallthrough (setRegAndDrop abs rd .top)) (s.writeReg64 rd v).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setRegAndDrop_top hrel rd v)⟩)

private theorem ok_writeReg32_top {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : Reg) (v : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough (setRegAndDrop abs rd .top)) (s.writeReg32 rd v).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq (rel_setRegAndDrop_top hrel rd (v.zeroExtend 64)) rfl rfl rfl rfl rfl⟩)

private theorem ok_writeReg64_orFpsr_top {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : Reg) (v : BitVec 64) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough (setRegAndDrop abs rd .top)) ((s.writeReg64 rd v).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq (rel_setRegAndDrop_top hrel rd v) rfl rfl rfl rfl rfl⟩)

private theorem ok_writeReg32_orFpsr_top {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (rd : Reg) (v : BitVec 32) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough (setRegAndDrop abs rd .top)) ((s.writeReg32 rd v).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq (rel_setRegAndDrop_top hrel rd (v.zeroExtend 64)) rfl rfl rfl rfl rfl⟩)

private theorem ok_setPState_orFpsr {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (ps : PState) (fl : BitVec 32) :
    StepGoal policy s0 s codeBase (.fallthrough abs.clearFlags) ((s.setPState ps).orFpsr fl).advancePC :=
  noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq (rel_setPState_clearFlags ps hrel) rfl rfl rfl rfl rfl⟩)

local macro "solve_vreg_tree" : tactic =>
  `(tactic|
    repeat (any_goals first
      | (with_reducible apply ok_ite) <;> intro _
      | with_reducible exact ok_writeVReg128 ‹_› _ _
      | with_reducible exact ok_writeVReg64 ‹_› _ _
      | with_reducible exact ok_writeVReg32 ‹_› _ _
      | with_reducible exact ok_writeVReg128_orFpsr ‹_› _ _ _
      | with_reducible exact ok_writeVReg64_orFpsr ‹_› _ _ _
      | with_reducible exact ok_writeVReg32_orFpsr ‹_› _ _ _
      | with_reducible exact ok_writeVReg16_orFpsr ‹_› _ _ _
      | with_reducible exact ok_applySimdResult ‹_› _ _
      | with_reducible exact ok_applySimdSat ‹_› _ _ _
      | with_reducible exact ok_setStatus_exc _
      | with_reducible exact ok_exc _))

local macro "solve_gpr_tree" : tactic =>
  `(tactic|
    repeat (any_goals first
      | (with_reducible apply ok_ite) <;> intro _
      | with_reducible exact ok_writeReg64_top ‹_› _ _
      | with_reducible exact ok_writeReg32_top ‹_› _ _
      | with_reducible exact ok_writeReg64_orFpsr_top ‹_› _ _ _
      | with_reducible exact ok_writeReg32_orFpsr_top ‹_› _ _ _
      | with_reducible exact ok_setStatus_exc _
      | with_reducible exact ok_exc _))

local macro "solve_pstate_tree" : tactic =>
  `(tactic|
    repeat (any_goals first
      | (with_reducible apply ok_ite) <;> intro _
      | with_reducible exact ok_setPState_orFpsr ‹_› _ _
      | with_reducible exact ok_setStatus_exc _
      | with_reducible exact ok_exc _))

theorem sound_fmovGprVec {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {eff : InstrEffect}
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : BitVec 5)
    (hchk : checkInstr policy abs (.fmovGprVec sf ftype rmode opcode rn rd) = some eff)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase eff (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s) := by
  dsimp only [checkInstr] at hchk
  by_cases hgpr : (opcode == 0b110#3 || opcode == 0b000#3 || opcode == 0b001#3) = true
  · simp only [hgpr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    apply ok_ite
    · intro _; solve_gpr_tree
    · intro h1
      apply ok_ite
      · intro h2
        have hne : (opcode == 0b110#3 || opcode == 0b000#3 || opcode == 0b001#3) = false := by
          have : opcode = 0b111#3 := beq_iff_eq.mp h2; subst this; rfl
        rw [hne] at hgpr; cases hgpr
      · intro _
        apply ok_ite
        · intro _; solve_gpr_tree
        · intro h3
          exfalso
          simp only [Bool.or_eq_true] at hgpr
          rcases hgpr with (h | h) | h
          · exact h1 h
          · exact h3 (by simp [h])
          · exact h3 (by simp [h])
  · simp only [hgpr, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hvec : (opcode == 0b111#3 || opcode == 0b010#3 || opcode == 0b011#3) = true
    · simp only [hvec, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      apply ok_ite
      · intro h1; exfalso; exact hgpr (by simp [h1])
      · intro _
        apply ok_ite
        · intro _; solve_vreg_tree
        · intro _
          apply ok_ite
          · intro h3; exfalso; simp only [Bool.or_eq_true] at h3
            rcases h3 with h | h <;> exact hgpr (by simp [h])
          · intro _
            apply ok_ite
            · intro h4
              exfalso
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h4
              rcases h4.2 with rfl | rfl <;> exact absurd hvec (by decide)
            · intro _
              apply ok_ite
              · intro _; solve_vreg_tree
              · intro _; exact ok_exc _
    · simp only [hvec, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      apply ok_ite
      · intro h1; exfalso; exact hgpr (by simp [h1])
      · intro _
        apply ok_ite
        · intro h2; exfalso; exact hvec (by simp [h2])
        · intro _
          apply ok_ite
          · intro h3; exfalso; simp only [Bool.or_eq_true] at h3
            rcases h3 with h | h <;> exact hgpr (by simp [h])
          · intro _
            apply ok_ite
            · intro _; solve_gpr_tree
            · intro _
              apply ok_ite
              · intro h5; exfalso; simp only [Bool.and_eq_true, Bool.or_eq_true] at h5
                rcases h5.2 with h | h <;> exact hvec (by simp [h])
              · intro _; exact ok_exc _

theorem sound_fpFixedConv {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {eff : InstrEffect}
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (scale : BitVec 6) (rn rd : BitVec 5)
    (hchk : checkInstr policy abs (.fpFixedConv sf ftype rmode opcode scale rn rd) = some eff)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase eff (execInstPure (.fpFixedConv sf ftype rmode opcode scale rn rd) s) := by
  dsimp only [checkInstr] at hchk
  by_cases hvec : (opcode == 0b010#3 || opcode == 0b011#3) = true
  · simp only [hvec, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    apply ok_ite; · intro _; exact ok_exc _
    · intro _
      apply ok_ite; · intro _; exact ok_setStatus_exc _
      · intro _
        apply ok_ite
        · intro h1
          exfalso; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1.2 with rfl | rfl <;> exact absurd hvec (by decide)
        · intro _
          apply ok_ite; · intro _; solve_vreg_tree
          · intro _; exact ok_exc _
  · simp only [hvec, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    apply ok_ite; · intro _; exact ok_exc _
    · intro _
      apply ok_ite; · intro _; exact ok_setStatus_exc _
      · intro _
        apply ok_ite; · intro _; solve_gpr_tree
        · intro _
          apply ok_ite
          · intro h2; exfalso; simp only [Bool.and_eq_true] at h2; exact hvec h2.2
          · intro _; exact ok_exc _

theorem sound_fpCompare {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {eff : InstrEffect}
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (rm : VReg) (op : BitVec 2) (rn : VReg) (opcode2 : BitVec 5)
    (hchk : checkInstr policy abs (.fpCompare ftype rm op rn opcode2) = some eff)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase eff (execInstPure (.fpCompare ftype rm op rn opcode2) s) := by
  simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
  dsimp only [execInstPure]
  solve_pstate_tree

theorem sound_fpCondCompare {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {eff : InstrEffect}
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn : VReg) (op : Bool) (nzcv : BitVec 4)
    (hchk : checkInstr policy abs (.fpCondCompare ftype rm cond rn op nzcv) = some eff)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase eff (execInstPure (.fpCondCompare ftype rm cond rn op nzcv) s) := by
  simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
  dsimp only [execInstPure]
  solve_pstate_tree

theorem sound_simdInsDup {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {eff : InstrEffect}
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : VReg)
    (hchk : checkInstr policy abs (.simdInsDup q op imm5 imm4 rn rd) = some eff)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase eff (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s) := by
  dsimp only [checkInstr] at hchk
  by_cases hmov : (!op && (imm4 == 0b0111#4 || imm4 == 0b0101#4)) = true
  · simp only [hmov, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    apply ok_ite; · intro _; exact ok_exc _
    · intro _
      apply ok_ite
      · intro h1; exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.1.2] at hmov; simp at hmov
      · intro _
        apply ok_ite
        · intro h2; exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h2; rw [h2.1.2] at hmov; simp at hmov
        · intro _
          apply ok_ite
          · intro h3; exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h3; rw [h3.2] at hmov; simp at hmov
          · intro _
            apply ok_ite
            · intro _; exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel _ _ _)⟩)
            · intro _
              apply ok_ite
              · intro _; exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel _ _ _)⟩)
              · intro _
                apply ok_ite
                · intro h6; exfalso; simp only [Bool.and_eq_true] at h6; rw [h6.2] at hmov; simp at hmov
                · intro _; exact ok_exc _
  · simp only [hmov, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    apply ok_ite; · intro _; exact ok_exc _
    · intro _
      apply ok_ite; · intro _; exact ok_writeVReg128 hrel _ _
      · intro _
        apply ok_ite; · intro _; exact ok_writeVReg128 hrel _ _
        · intro _
          apply ok_ite; · intro _; exact ok_writeVReg128 hrel _ _
          · intro _
            apply ok_ite
            · intro h4; exfalso; simp only [Bool.and_eq_true] at h4
              exact hmov (by simp [h4.1.1, h4.1.2])
            · intro _
              apply ok_ite
              · intro h5; exfalso; simp only [Bool.and_eq_true] at h5
                exact hmov (by simp [h5.1.1, h5.1.2])
              · intro _
                apply ok_ite; · intro _; exact ok_writeVReg128 hrel _ _
                · intro _; exact ok_exc _

private theorem sound_pure_fpDataProc1 {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.fpDataProc1 ftype opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_fpDataProc2 {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.fpDataProc2 ftype rm opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_fpImm {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (imm8 : BitVec 8) (rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.fpImm ftype imm8 rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_fpCondSelect {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.fpCondSelect ftype rm cond rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_fpDataProc3 {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (ftype : BitVec 2) (o1 : Bool) (rm : VReg) (o0 : Bool) (ra rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.fpDataProc3 ftype o1 rm o0 ra rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdImmShift {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdImmShift q op immh immb opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdThreeSame {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q u : Bool) (size : BitVec 2) (rm : VReg) (opcode : BitVec 5) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdThreeSame q u size rm opcode rn rd) s) := by
  dsimp only [execInstPure]
  solve_vreg_tree
  all_goals (split <;> solve_vreg_tree)

private theorem sound_pure_simdTwoRegMisc {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdAcrossLanes {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdAcrossLanes q u size opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdPermute {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q : Bool) (size : BitVec 2) (rm : VReg) (opcode : BitVec 3) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdPermute q size rm opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdExt {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q : Bool) (rm : VReg) (imm4 : BitVec 4) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdExt q rm imm4 rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdTbl {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q : Bool) (rm : VReg) (len : BitVec 2) (isTbx : Bool) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdTbl q rm len isTbx rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_simdThreeDiff {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (q u : Bool) (size : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (hrel : OriginStateRel s0 codeBase abs s) :
    StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure (.simdThreeDiff q u size rm opcode rn rd) s) := by
  dsimp only [execInstPure]; solve_vreg_tree

private theorem sound_pure_crypto {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (inst : Instr) (hrel : OriginStateRel s0 codeBase abs s) :
    match inst with
    | .simdAddpScalar _ _ | .simdDupScalar _ _ _ | .simdShlScalar _ _ _
    | .simdPmull _ _ _ _ _ | .aes _ _ _ | .cryptoSha2Reg _ _ _
    | .cryptoSha3Reg _ _ _ _ | .cryptoSha512Reg2 _ _ | .cryptoSha512Reg3 _ _ _ _
    | .cryptoSha3FourReg _ _ _ _ _ | .cryptoXar _ _ _ _ =>
      StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure inst s)
    | _ => True := by
  cases inst <;> try trivial
  all_goals (dsimp only [execInstPure]; solve_vreg_tree)

/-- Dispatches pure FP, AdvSIMD, and crypto instruction soundness for `checkInstr_sound`. -/
theorem sound_simd_pure_vreg {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (inst : Instr) (hrel : OriginStateRel s0 codeBase abs s) :
    match inst with
    | .fpDataProc1 _ _ _ _ | .fpDataProc2 _ _ _ _ _ | .fpImm _ _ _ | .fpCondSelect _ _ _ _ _
    | .fpDataProc3 _ _ _ _ _ _ _
    | .simdImmShift _ _ _ _ _ _ _ | .simdThreeSame _ _ _ _ _ _ _ | .simdTwoRegMisc _ _ _ _ _ _
    | .simdAcrossLanes _ _ _ _ _ _ | .simdPermute _ _ _ _ _ _ | .simdExt _ _ _ _ _ | .simdTbl _ _ _ _ _ _
    | .simdAddpScalar _ _ | .simdDupScalar _ _ _ | .simdShlScalar _ _ _ | .simdPmull _ _ _ _ _
    | .simdThreeDiff _ _ _ _ _ _ _ | .aes _ _ _ | .cryptoSha2Reg _ _ _
    | .cryptoSha3Reg _ _ _ _ | .cryptoSha512Reg2 _ _ | .cryptoSha512Reg3 _ _ _ _
    | .cryptoSha3FourReg _ _ _ _ _ | .cryptoXar _ _ _ _ =>
      StepGoal policy s0 s codeBase (.fallthrough abs) (execInstPure inst s)
    | _ => True := by
  cases inst with
  | fpDataProc1 ftype opcode rn rd => exact sound_pure_fpDataProc1 ftype opcode rn rd hrel
  | fpDataProc2 ftype rm opcode rn rd => exact sound_pure_fpDataProc2 ftype rm opcode rn rd hrel
  | fpImm ftype imm8 rd => exact sound_pure_fpImm ftype imm8 rd hrel
  | fpCondSelect ftype rm cond rn rd => exact sound_pure_fpCondSelect ftype rm cond rn rd hrel
  | fpDataProc3 ftype o1 rm o0 ra rn rd => exact sound_pure_fpDataProc3 ftype o1 rm o0 ra rn rd hrel
  | simdImmShift q op immh immb opcode rn rd => exact sound_pure_simdImmShift q op immh immb opcode rn rd hrel
  | simdThreeSame q u size rm opcode rn rd => exact sound_pure_simdThreeSame q u size rm opcode rn rd hrel
  | simdTwoRegMisc q u size opcode rn rd => exact sound_pure_simdTwoRegMisc q u size opcode rn rd hrel
  | simdAcrossLanes q u size opcode rn rd => exact sound_pure_simdAcrossLanes q u size opcode rn rd hrel
  | simdPermute q size rm opcode rn rd => exact sound_pure_simdPermute q size rm opcode rn rd hrel
  | simdExt q rm imm4 rn rd => exact sound_pure_simdExt q rm imm4 rn rd hrel
  | simdTbl q rm len isTbx rn rd => exact sound_pure_simdTbl q rm len isTbx rn rd hrel
  | simdThreeDiff q u size rm opcode rn rd => exact sound_pure_simdThreeDiff q u size rm opcode rn rd hrel
  | simdAddpScalar rn rd => exact sound_pure_crypto (.simdAddpScalar rn rd) hrel
  | simdDupScalar imm5 rn rd => exact sound_pure_crypto (.simdDupScalar imm5 rn rd) hrel
  | simdShlScalar shift rn rd => exact sound_pure_crypto (.simdShlScalar shift rn rd) hrel
  | simdPmull q is64 rm rn rd => exact sound_pure_crypto (.simdPmull q is64 rm rn rd) hrel
  | aes op rd rn => exact sound_pure_crypto (.aes op rd rn) hrel
  | cryptoSha2Reg opcode rn rd => exact sound_pure_crypto (.cryptoSha2Reg opcode rn rd) hrel
  | cryptoSha3Reg opcode rm rn rd => exact sound_pure_crypto (.cryptoSha3Reg opcode rm rn rd) hrel
  | cryptoSha512Reg2 rn rd => exact sound_pure_crypto (.cryptoSha512Reg2 rn rd) hrel
  | cryptoSha512Reg3 opcode rm rn rd => exact sound_pure_crypto (.cryptoSha512Reg3 opcode rm rn rd) hrel
  | cryptoSha3FourReg isBcax rm ra rn rd => exact sound_pure_crypto (.cryptoSha3FourReg isBcax rm ra rn rd) hrel
  | cryptoXar rm imm6 rn rd => exact sound_pure_crypto (.cryptoXar rm imm6 rn rd) hrel
  | _ => trivial

end ProofLib.Arm64.Origin
