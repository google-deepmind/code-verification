/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.FastToState
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsMem
public import BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsAlu
import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
import BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase

/-!
# `CellsHavePerm` and `TagsBounded` Invariant Preservation (`Reloc.Invariants`)

Proves preservation of `CellsHavePerm` and `TagsBounded` across pure concrete instructions
(`fastEvalPureConcrete_preserves_inv`), and re-exports `relocEvalMem_preserves_inv`,
`relocEvalTaggedAlu_preserves_inv`, and `relocForkCbz_preserves_inv`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.Invariants

set_option autoImplicit false

open Arm64 (
  CpuState Instr Mem Memory PState Program Reg State Width
  execAddSubCarry execAddSubExt execAddSubImm execAddSubShift execBitfield execCondCompare
  execCondSelect execDataProc1 execDataProc2 execDataProc3 execInstPure execLogicalImm
  execLogicalShift execMoveWide
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (fastEvalInstPlaced)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RelocAgrees RelocMeta RelocState getGprTag getMemByteTag getVRegTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.FastToState (
  clearInstDestTags instInputsConcrete
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (
  CellsHavePerm TagsBounded regTagBounded_concrete tagsBounded_setGprTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase (
  byteTagBounded_concrete tagsBounded_setVRegTag vregTagBounded_concrete
)

public section

export BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsMem (relocEvalMem_preserves_inv)
export BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsAlu (
  relocEvalTaggedAlu_preserves_inv relocForkCbz_preserves_inv
)

/-! ## Pure Concrete Instructions (`fastEvalPureConcrete_preserves_inv`) -/

private theorem mem_writeReg64 (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by cases r <;> rfl
private theorem mem_writeReg32 (s : State) (r : Reg) (v : BitVec 32) : (s.writeReg32 r v).mem = s.mem := by cases r <;> rfl
private theorem mem_writeReg (s : State) (w : Width) (r : Reg) (v : BitVec 64) : (s.writeReg w r v).mem = s.mem := by cases w <;> simp [CpuState.writeReg, mem_writeReg64]
private theorem mem_writeVReg128 (s : State) (i : BitVec 5) (v : BitVec 128) : (s.writeVReg128 i v).mem = s.mem := rfl
private theorem mem_writeVReg64 (s : State) (i : BitVec 5) (v : BitVec 64) : (s.writeVReg64 i v).mem = s.mem := rfl
private theorem mem_writeVReg32 (s : State) (i : BitVec 5) (v : BitVec 32) : (s.writeVReg32 i v).mem = s.mem := rfl
private theorem mem_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
private theorem mem_advancePC (s : State) : s.advancePC.mem = s.mem := rfl
private theorem mem_setPState (s : State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem mem_setFpsr (s : State) (f : BitVec 32) : (s.setFpsr f).mem = s.mem := rfl
private theorem mem_orFpsr (s : State) (f : BitVec 32) : (s.orFpsr f).mem = s.mem := rfl
private theorem mem_applySimdResult (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (Arm64.applySimdResult s rd r).mem = s.mem := by cases r <;> rfl
private theorem mem_applySimdSatResult (s : State) (rd : BitVec 5) (r : Except String (BitVec 128))
    (sat : Option (BitVec 32)) : (Arm64.applySimdSatResult s rd r sat).mem = s.mem := by
  cases r with
  | error _ => rfl
  | ok _ => cases sat <;> rfl

private theorem mem_ite_eq {c : Prop} [Decidable c] (a b : State) :
    (if c then a else b).mem = if c then a.mem else b.mem := by
  split <;> rfl

theorem execInstPure_mem_of_inputsConcrete {inst : Instr} {rm : RelocMeta}
    (hconc : instInputsConcrete inst rm = true) (s : State) :
    (execInstPure inst s).mem = s.mem := by
  cases inst with
  | adr _ _ _ | extr _ _ _ _ _ | b _ | bl _ | bCond _ _ | br _ | blr _ | ret _
  | nop | hint _ | prfm _ _ | prfmLit _ _ | barrier _ _ | fpCompare _ _ _ _ _
  | simdAcrossLanes _ _ _ _ _ _ | simdPmull _ _ _ _ _ | simdExt _ _ _ _ _
  | simdTbl _ _ _ _ _ _ | simdPermute _ _ _ _ _ _ | simdThreeDiff _ _ _ _ _ _ _
  | simdAddpScalar _ _ | simdDupScalar _ _ _ | simdShlScalar _ _ _
  | cryptoSha2Reg _ _ _ | cryptoSha3Reg _ _ _ _ | cryptoSha512Reg2 _ _
  | cryptoSha512Reg3 _ _ _ _ | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _
  | cbz _ _ _ _ | tbz _ _ _ _ _ | sysReg _ _ _
  | fmovGprVec _ _ _ _ _ _ | simdImmShift _ _ _ _ _ _ _ | simdInsDup _ _ _ _ _ _
  | simdThreeSame _ _ _ _ _ _ _ | simdTwoRegMisc _ _ _ _ _ _ =>
    simp only [execInstPure, mem_ite_eq, mem_advancePC, mem_setPC, mem_writeReg64,
      mem_writeReg32, mem_writeReg, mem_writeVReg128, mem_writeVReg64, mem_writeVReg32,
      mem_setFpsr, mem_orFpsr, mem_applySimdResult, mem_applySimdSatResult, ite_self]
    all_goals repeat (first | rfl | split | simp only [mem_applySimdSatResult])
  | addSubImm _ _ _ _ _ _ | addSubShift _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _
  | addSubCarry _ _ _ _ _ | logicalImm _ _ _ _ _ | logicalShift _ _ _ _ _ _ _
  | moveWide _ _ _ _ _ | bitfield _ _ _ _ _ _ | condSelect _ _ _ _ _ _
  | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _
  | dataProc1 _ _ _ _ | dataProc2 _ _ _ _ _ | dataProc3 _ _ _ _ _ _ =>
    simp only [execInstPure, execAddSubImm, execAddSubShift, execAddSubExt, execAddSubCarry,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execCondSelect,
      execCondCompare, execDataProc1, execDataProc2, execDataProc3, mem_ite_eq,
      mem_advancePC, mem_writeReg, mem_setPState]
    all_goals repeat (first | rfl | split)
  | aes op _ _ =>
    cases op <;> rfl
  | _ => nomatch hconc

private theorem clearInstDestTags_preserves_tagsBounded (inst : Instr) {rm : RelocMeta}
    (htb : TagsBounded rm) : TagsBounded (clearInstDestTags inst rm) := by
  cases inst with
  | adr _ _ _ | addSubImm _ _ _ _ _ _ | logicalImm _ _ _ _ _ | moveWide _ _ _ _ _
  | bitfield _ _ _ _ _ _ | extr _ _ _ _ _ | logicalShift _ _ _ _ _ _ _
  | addSubShift _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubCarry _ _ _ _ _
  | condSelect _ _ _ _ _ _ | dataProc1 _ _ _ _ | dataProc2 _ _ _ _ _ | dataProc3 _ _ _ _ _ _
  | bl _ | blr _ =>
    dsimp only [clearInstDestTags]
    exact tagsBounded_setGprTag htb _ (regTagBounded_concrete _)
  | aes _ _ _ | cryptoSha2Reg _ _ _ | cryptoSha3Reg _ _ _ _ | cryptoSha512Reg2 _ _
  | cryptoSha512Reg3 _ _ _ _ | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _
  | simdImmShift _ _ _ _ _ _ _ | simdThreeSame _ _ _ _ _ _ _ | simdTwoRegMisc _ _ _ _ _ _
  | simdAcrossLanes _ _ _ _ _ _ | simdPmull _ _ _ _ _ | simdExt _ _ _ _ _
  | simdTbl _ _ _ _ _ _ | simdPermute _ _ _ _ _ _ | simdThreeDiff _ _ _ _ _ _ _
  | simdAddpScalar _ _ | simdDupScalar _ _ _ | simdShlScalar _ _ _ =>
    exact tagsBounded_setVRegTag htb _ (vregTagBounded_concrete _)
  | sysReg isRead _ rt =>
    dsimp only [clearInstDestTags]; split
    · exact tagsBounded_setGprTag htb rt (regTagBounded_concrete _)
    · exact htb
  | fmovGprVec _ _ _ opcode _ rd =>
    dsimp only [clearInstDestTags]; split
    · exact tagsBounded_setVRegTag htb rd (vregTagBounded_concrete _)
    · exact tagsBounded_setGprTag htb (Reg.fromZRBits rd) (regTagBounded_concrete _)
  | simdInsDup _ op _ imm4 _ rd =>
    dsimp only [clearInstDestTags]; split
    · exact tagsBounded_setGprTag htb (Reg.fromZRBits rd) (regTagBounded_concrete _)
    · exact tagsBounded_setVRegTag htb rd (vregTagBounded_concrete _)
  | _ => exact htb

/-- Any concrete-input non-memory instruction evaluated via `fastEvalInstPlaced` preserves
`CellsHavePerm` and `TagsBounded` after clearing its destination tags. -/
theorem fastEvalPureConcrete_preserves_inv {inst : Instr} {st : RelocState} {fs' : FastState}
    (hconc : instInputsConcrete inst st.rm = true)
    (heval : fastEvalInstPlaced inst st.fs = some fs')
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) :
    CellsHavePerm fs'.mem ∧ TagsBounded (clearInstDestTags inst st.rm) := by
  have hnot : inst ≠ .system false 0#16 := fun hsys => by subst hsys; nomatch hconc
  let s0 : State := FastToState.FastState.toState st.fs
  have hs0 : st.fs.Agrees s0 := FastToState.FastState.toState_agrees st.fs
  let prog : Program := { (default : Program) with svc := Arm64.Syscall.standard }
  obtain ⟨s0', hstep0, hag0, _⟩ :=
    Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced.fastEvalInstPlaced_sound
      (prog := prog) rfl hs0 heval
  have hs0'_eq : s0' = execInstPure inst s0 := by
    simpa [Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar.InstStepDet, hnot] using hstep0
  subst hs0'_eq
  have hmem_eq : (execInstPure inst s0).mem = s0.mem := execInstPure_mem_of_inputsConcrete hconc s0
  refine ⟨fun a b => ?_, clearInstDestTags_preserves_tagsBounded inst htb⟩
  rw [hag0.mem a, hmem_eq, ← hs0.mem a]
  exact hclean a b

end

end BugInjection.Proofs.Spec.CliExec.Reloc.Invariants
