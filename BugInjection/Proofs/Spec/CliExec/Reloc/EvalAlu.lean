/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore

/-!
# Tagged Non-Memory ALU & Branch Evaluators (`Reloc.EvalAlu`)

Top-level dispatch (`relocEvalTaggedAlu`), sound `cbz` branch forking (`relocForkCbz`), and
soundness theorems (`relocEvalTaggedAlu_sound`, `relocForkCbz_sound`) covering every tagged
non-memory, non-syscall instruction in the relocation-abstracted CLI evaluator.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu

public section

set_option autoImplicit false

open Arm64 (
  CpuState Instr PState Reg State Width execAddSubExt execAddSubImm execAddSubShift
  execBitfield execCondCompare execCondSelect execDataProc3 execInstPure execLogicalImm
  execLogicalShift
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocAgrees RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore (
  keepsFrozen_refl relocAgrees_advancePC relocAgrees_setPC
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith (
  relocEvalAddSubExt relocEvalAddSubExt_sound relocEvalAddSubImm relocEvalAddSubImm_sound
  relocEvalAddSubShift relocEvalAddSubShift_sound relocEvalDataProc3 relocEvalDataProc3_sound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic (
  relocEvalLogicalImm relocEvalLogicalImm_sound relocEvalLogicalShift relocEvalLogicalShift_sound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl (
  relocEvalBitfield relocEvalBitfield_sound relocEvalCbz relocEvalCbz_sound
  relocEvalCondCompareImm relocEvalCondCompareImm_sound relocEvalCondCompareReg
  relocEvalCondCompareReg_sound relocEvalCondSelect relocEvalCondSelect_sound
  relocEvalTbz relocEvalTbz_sound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd (
  relocEvalFmovGprVec relocEvalFmovGprVec_sound relocEvalSimdInsDup relocEvalSimdInsDup_sound
  relocEvalSimdThreeSame relocEvalSimdThreeSame_sound
)

/-! ## Private Memory-Preservation Helpers -/

private theorem mem_advancePC (s : State) : s.advancePC.mem = s.mem := rfl
private theorem mem_setPState (s : State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem mem_writeVReg128 (s : State) (v : BitVec 5) (x : BitVec 128) :
    (s.writeVReg128 v x).mem = s.mem := rfl
private theorem mem_writeVReg64 (s : State) (v : BitVec 5) (x : BitVec 64) :
    (s.writeVReg64 v x).mem = s.mem := rfl

private theorem mem_writeReg64 (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_writeReg (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> simp [CpuState.writeReg, mem_writeReg64]

private theorem keepsFrozen_of_mem_eq {s s' : State} (h : s'.mem = s.mem) :
    s.mem.KeepsFrozen s'.mem := by
  rw [h]; exact keepsFrozen_refl s.mem

/-! ## Top-Level Tagged ALU Evaluator & `cbz` Branch Forker -/

@[expose] def relocEvalTaggedAlu (inst : Arm64.Instr) (st : RelocState) : Option RelocState :=
  match inst with
  | .addSubImm w op rd rn imm12 shift12 => relocEvalAddSubImm w op rd rn imm12 shift12 st
  | .addSubShift w op rd rn rm shift amount => relocEvalAddSubShift w op rd rn rm shift amount st
  | .addSubExt w op rd rn rm ext amount => relocEvalAddSubExt w op rd rn rm ext amount st
  | .logicalShift w op rd rn rm shift amount => relocEvalLogicalShift w op rd rn rm shift amount st
  | .logicalImm w op rd rn mask => relocEvalLogicalImm w op rd rn mask st
  | .bitfield w op rd rn immr imms => relocEvalBitfield w op rd rn immr imms st
  | .condSelect w op rd rn rm cond => relocEvalCondSelect w op rd rn rm cond st
  | .condCompareImm w isSub rn imm5 nzcv cond => relocEvalCondCompareImm w isSub rn imm5 nzcv cond st
  | .condCompareReg w isSub rn rm nzcv cond => relocEvalCondCompareReg w isSub rn rm nzcv cond st
  | .dataProc3 w op rd rn rm ra => relocEvalDataProc3 w op rd rn rm ra st
  | .cbz w isNotZero rt offset => relocEvalCbz w isNotZero rt offset st
  | .tbz _ isNotZero rt bitPos offset => relocEvalTbz isNotZero rt bitPos offset st
  | .simdThreeSame q u size rm opcode rn rd => relocEvalSimdThreeSame q u size rm opcode rn rd st
  | .fmovGprVec sf ftype rmode opcode rn rd => relocEvalFmovGprVec sf ftype rmode opcode rn rd st
  | .simdInsDup q op imm5 imm4 rn rd => relocEvalSimdInsDup q op imm5 imm4 rn rd st
  | _ => none

@[expose] def relocForkCbz (inst : Arm64.Instr) (st : RelocState) :
    Option (RelocState × RelocState) :=
  match inst with
  | .cbz _ isNotZero (.gpr idx) offset =>
    if idx == 31#5 then none
    else
      let st0 : RelocState :=
        { st with fs := if !isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC }
      let st1 : RelocState :=
        { st with fs := if isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC }
      some (st0, st1)
  | _ => none

/-! ## Soundness Theorems -/

theorem relocForkCbz_sound {inst : Arm64.Instr} {st st0 st1 : RelocState}
    {env : Nat → BitVec 64} {s : Arm64.State}
    (hag : RelocAgrees st env s)
    (hfork : relocForkCbz inst st = some (st0, st1)) :
    inst ≠ .system false 0#16 ∧
    (RelocAgrees st0 env (Arm64.execInstPure inst s) ∨
     RelocAgrees st1 env (Arm64.execInstPure inst s)) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem := by
  unfold relocForkCbz at hfork
  cases inst with
  | cbz w isNotZero rt offset =>
    cases rt with
    | sp | xzr => nomatch hfork
    | gpr idx =>
      dsimp only at hfork
      split at hfork
      · nomatch hfork
      · injection hfork with hp
        have h0 : st0 = { st with fs := if !isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC } :=
          (Prod.mk.inj hp).1.symm
        have h1 : st1 = { st with fs := if isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC } :=
          (Prod.mk.inj hp).2.symm
        subst h0; subst h1
        refine ⟨by nofun, ?_, ?_⟩
        · simp only [execInstPure, ← hag.pc]
          cases hzero : (s.readReg w (.gpr idx) == 0#64) <;> cases isNotZero
          · exact Or.inr (by simp [relocAgrees_advancePC hag])
          · exact Or.inr (by simp [relocAgrees_setPC hag])
          · exact Or.inl (by simp [relocAgrees_setPC hag])
          · exact Or.inl (by simp [relocAgrees_advancePC hag])
        · apply keepsFrozen_of_mem_eq
          simp only [execInstPure]
          split <;> split <;> rfl
  | _ => nomatch hfork

theorem relocEvalTaggedAlu_sound {inst : Arm64.Instr} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : Arm64.State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalTaggedAlu inst st = some st') :
    inst ≠ .system false 0#16 ∧
    RelocAgrees st' env (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    refine ⟨by nofun, relocEvalAddSubImm_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execAddSubImm, mem_advancePC]
    split <;> simp only [mem_setPState, mem_writeReg]
  | addSubShift w op rd rn rm shift amount =>
    refine ⟨by nofun, relocEvalAddSubShift_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execAddSubShift, mem_advancePC]
    split <;> simp only [mem_setPState, mem_writeReg]
  | addSubExt w op rd rn rm ext amount =>
    refine ⟨by nofun, relocEvalAddSubExt_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execAddSubExt, mem_advancePC]
    split <;> simp only [mem_setPState, mem_writeReg]
  | logicalShift w op rd rn rm shift amount =>
    refine ⟨by nofun, relocEvalLogicalShift_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execLogicalShift, mem_advancePC]
    split <;> simp only [mem_setPState, mem_writeReg]
  | logicalImm w op rd rn mask =>
    refine ⟨by nofun, relocEvalLogicalImm_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execLogicalImm, mem_advancePC]
    split <;> simp only [mem_setPState, mem_writeReg]
  | bitfield w op rd rn immr imms =>
    refine ⟨by nofun, relocEvalBitfield_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execBitfield, mem_advancePC, mem_writeReg]
  | condSelect w op rd rn rm cond =>
    refine ⟨by nofun, relocEvalCondSelect_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execCondSelect, mem_advancePC, mem_writeReg]
  | condCompareImm w isSub rn imm5 nzcv cond =>
    refine ⟨by nofun, relocEvalCondCompareImm_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execCondCompare]
    split
    · simp only [mem_advancePC]; split <;> rfl
    · rfl
  | condCompareReg w isSub rn rm nzcv cond =>
    refine ⟨by nofun, relocEvalCondCompareReg_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execCondCompare]
    split
    · simp only [mem_advancePC]; split <;> rfl
    · rfl
  | dataProc3 w op rd rn rm ra =>
    refine ⟨by nofun, relocEvalDataProc3_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure, execDataProc3, mem_advancePC, mem_writeReg]
  | cbz w isNotZero rt offset =>
    refine ⟨by nofun, relocEvalCbz_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure]; split <;> split <;> rfl
  | tbz w isNotZero rt bitPos offset =>
    refine ⟨by nofun, relocEvalTbz_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    simp only [execInstPure]; split <;> rfl
  | simdThreeSame q u size rm opcode rn rd =>
    refine ⟨by nofun, relocEvalSimdThreeSame_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    unfold relocEvalTaggedAlu relocEvalSimdThreeSame at heval; dsimp only at heval
    split at heval
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      simp only [execInstPure, beq_self_eq_true, ↓reduceIte, mem_advancePC, mem_writeVReg128]
    · nomatch heval
  | fmovGprVec sf ftype rmode opcode rn rd =>
    refine ⟨by nofun, relocEvalFmovGprVec_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    unfold relocEvalTaggedAlu relocEvalFmovGprVec at heval; dsimp only at heval
    split at heval
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, mem_advancePC, mem_writeReg64]
    · split at heval
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, show (0b10#2 == 0b01#2) = false by decide,
          mem_advancePC, mem_writeReg64]
      · split at heval
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.true_and,
            Bool.false_eq_true, ↓reduceIte, show (0b111#3 == 0b110#3) = false by decide,
            mem_advancePC, mem_writeVReg64]
        · split at heval
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte, show (0b111#3 == 0b110#3) = false by decide,
              show (0b10#2 == 0b01#2) = false by decide, mem_advancePC, mem_writeVReg128]
          · nomatch heval
  | simdInsDup q op imm5 imm4 rn rd =>
    refine ⟨by nofun, relocEvalSimdInsDup_sound hag heval, keepsFrozen_of_mem_eq ?_⟩
    unfold relocEvalTaggedAlu relocEvalSimdInsDup at heval; dsimp only at heval
    split at heval
    · rename_i hq5; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hq5
      rcases hq5 with ⟨rfl, himm5⟩
      split at heval
      · rename_i h1; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rcases himm5 with rfl | rfl <;>
          simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b01000#5) == 0#4) = false by decide,
            show (BitVec.extractLsb' 0 4 (0b11000#5) == 0#4) = false by decide,
            show (BitVec.extractLsb' 0 1 (0b01000#5) == 1#1) = false by decide,
            show (BitVec.extractLsb' 0 1 (0b11000#5) == 1#1) = false by decide,
            show (BitVec.extractLsb' 0 2 (0b01000#5) == 2#2) = false by decide,
            show (BitVec.extractLsb' 0 2 (0b11000#5) == 2#2) = false by decide,
            show (BitVec.extractLsb' 0 3 (0b01000#5) == 4#3) = false by decide,
            show (BitVec.extractLsb' 0 3 (0b11000#5) == 4#3) = false by decide,
            Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
            beq_self_eq_true, Bool.and_true, mem_advancePC, mem_writeVReg128]
      · split at heval
        · rename_i h2; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
          rcases h2 with ⟨rfl, rfl⟩
          rcases himm5 with rfl | rfl <;>
            simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b01000#5) == 0#4) = false by decide,
              show (BitVec.extractLsb' 0 4 (0b11000#5) == 0#4) = false by decide,
              show (BitVec.extractLsb' 0 1 (0b01000#5) == 1#1) = false by decide,
              show (BitVec.extractLsb' 0 1 (0b11000#5) == 1#1) = false by decide,
              show (BitVec.extractLsb' 0 2 (0b01000#5) == 2#2) = false by decide,
              show (BitVec.extractLsb' 0 2 (0b11000#5) == 2#2) = false by decide,
              show (BitVec.extractLsb' 0 3 (0b01000#5) == 4#3) = false by decide,
              show (BitVec.extractLsb' 0 3 (0b11000#5) == 4#3) = false by decide,
              show (0b0011#4 == 0b0001#4) = false by decide, show (0b0011#4 == 0b0000#4) = false by decide,
              Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
              beq_self_eq_true, Bool.and_true, mem_advancePC, mem_writeVReg128]
        · split at heval
          · rename_i h3; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
            rcases h3 with ⟨rfl, rfl⟩
            rcases himm5 with rfl | rfl <;>
              simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b01000#5) == 0#4) = false by decide,
                show (BitVec.extractLsb' 0 4 (0b11000#5) == 0#4) = false by decide,
                show (BitVec.extractLsb' 0 1 (0b01000#5) == 1#1) = false by decide,
                show (BitVec.extractLsb' 0 1 (0b11000#5) == 1#1) = false by decide,
                show (BitVec.extractLsb' 0 2 (0b01000#5) == 2#2) = false by decide,
                show (BitVec.extractLsb' 0 2 (0b11000#5) == 2#2) = false by decide,
                show (BitVec.extractLsb' 0 3 (0b01000#5) == 4#3) = false by decide,
                show (BitVec.extractLsb' 0 3 (0b11000#5) == 4#3) = false by decide,
                show (0b0111#4 == 0b0001#4) = false by decide, show (0b0111#4 == 0b0000#4) = false by decide,
                show (0b0111#4 == 0b0011#4) = false by decide,
                Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
                beq_self_eq_true, Bool.and_true, Bool.true_or, mem_advancePC, mem_writeReg]
          · nomatch heval
    · nomatch heval
  | _ => nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
