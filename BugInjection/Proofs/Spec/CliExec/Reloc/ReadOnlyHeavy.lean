/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.StateEq
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval
import BugInjection.Proofs.Spec.CliExec.RadixMemAux
import BugInjection.Proofs.Spec.CliExec.FastState
import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
import BugInjection.Proofs.Spec.CliExec.Reloc.FastToState
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd
import BugInjection.Proofs.Spec.CliExec.Reloc.Invariants

/-!
# Heavy-State Preservation for Read-Only Relocatable Steps (`Reloc.ReadOnlyHeavy`)

Proves that `relocForkCbz` and every read-only (`isReadOnlyRelocInst inst = true`) instruction
evaluated by `relocEvalInst` / `relocEvalInstAbortSig` preserve `ExtSameHeavyState`, justifying
O(1) `relocStateEqNoMem` equality checks in bounded `cbz` reconvergence (`tryJoinLoop`,
`tryJoinLoopAbortSig`) without traversing `FastMem` or `MemTags` radix trees in the Lean kernel.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy

set_option autoImplicit false

open Arm64 (Instr PState Program Reg State Width execInstPure)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (withForcedBinTree_eq)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (fastEvalInstPlaced)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RegTag RelocMeta RelocState VRegTag getGprTag setGprTag setVRegTag withForcedRegTag_eq
  withForcedVRegTag_eq
)
open BugInjection.Proofs.Spec.CliExec.Reloc.FastToState (
  FastState.toState FastState.toState_agrees clearInstDestTags instInputsConcrete
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem (
  relocEvalMem relocExecLdp relocExecLdr relocExecLdrLit
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr (
  checkAccessLoc relocAdvancePC relocApplyWriteback relocWriteReg relocWriteReg64 relocWriteVReg128
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd (
  relocExecLdpSimd relocExecLdrSimd relocExecLdrSimdLit
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic (relocExecLdarStlr)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith (
  applyOptPStateFs relocEvalAddSubExt relocEvalAddSubImm relocEvalAddSubShift
  relocEvalDataProc3 writeGprChecked
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic (
  andMaskTag orrShiftTag relocEvalLogicalImm relocEvalLogicalShift
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl (
  relocEvalBitfield relocEvalCbz relocEvalCondCompareImm relocEvalCondCompareReg
  relocEvalCondSelect relocEvalTbz
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd (
  relocEvalFmovGprVec relocEvalSimdInsDup relocEvalSimdThreeSame
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu (relocEvalTaggedAlu relocForkCbz)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (RelocAbortSigState)
open BugInjection.Proofs.Spec.CliExec.Reloc.StateEq (
  ExtSameHeavyState SameHeavyState execInstPure_os_eq extSameHeavyState_of_sameHeavy
  isReadOnlyRelocInst sameHeavyState_refl sameHeavyState_trans
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval (relocEvalInst relocEvalInstAbortSig)
open BugInjection.Proofs.Spec.CliExec.Reloc.Invariants (execInstPure_mem_of_inputsConcrete)

/-! ## Private Primitive Heavy-State Preservation Helpers -/

private theorem of_ite_none {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : x = some y := by
  cases c <;> simp at h; exact h

private theorem of_ite_none_p {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : x = some y := by
  by_cases hc : c <;> simp [hc] at h; exact h

private theorem sameHeavy_setGprTag (fs : FastState) (rm : RelocMeta) (r : Reg) (t : RegTag) :
    SameHeavyState ⟨fs, setGprTag rm r t⟩ ⟨fs, rm⟩ := by
  cases r with
  | gpr idx =>
    dsimp only [setGprTag]
    split
    · exact sameHeavyState_refl _
    · split
      · exact sameHeavyState_refl _
      · exact sameHeavyState_refl _
      · simp only [withForcedRegTag_eq, withForcedBinTree_eq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sp | xzr => exact sameHeavyState_refl _

private theorem sameHeavy_setVRegTag (fs : FastState) (rm : RelocMeta) (i : BitVec 5) (t : VRegTag) :
    SameHeavyState ⟨fs, setVRegTag rm i t⟩ ⟨fs, rm⟩ := by
  dsimp only [setVRegTag]
  split
  · exact sameHeavyState_refl _
  · exact sameHeavyState_refl _
  · simp only [withForcedVRegTag_eq, withForcedBinTree_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameHeavy_clearInstDestTags (inst : Instr) (fs : FastState) (rm : RelocMeta) :
    SameHeavyState ⟨fs, clearInstDestTags inst rm⟩ ⟨fs, rm⟩ := by
  cases inst with
  | adr _ _ _ | addSubImm _ _ _ _ _ _ | logicalImm _ _ _ _ _ | moveWide _ _ _ _ _
  | bitfield _ _ _ _ _ _ | extr _ _ _ _ _ | logicalShift _ _ _ _ _ _ _
  | addSubShift _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _ | addSubCarry _ _ _ _ _
  | condSelect _ _ _ _ _ _ | dataProc1 _ _ _ _ | dataProc2 _ _ _ _ _ | dataProc3 _ _ _ _ _ _
  | bl _ | blr _ => exact sameHeavy_setGprTag _ _ _ _
  | aes _ _ _ | cryptoSha2Reg _ _ _ | cryptoSha3Reg _ _ _ _ | cryptoSha512Reg2 _ _
  | cryptoSha512Reg3 _ _ _ _ | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _
  | simdImmShift _ _ _ _ _ _ _ | simdThreeSame _ _ _ _ _ _ _ | simdTwoRegMisc _ _ _ _ _ _
  | simdAcrossLanes _ _ _ _ _ _ | simdPmull _ _ _ _ _ | simdExt _ _ _ _ _
  | simdTbl _ _ _ _ _ _ | simdPermute _ _ _ _ _ _ | simdThreeDiff _ _ _ _ _ _ _
  | simdAddpScalar _ _ | simdDupScalar _ _ _ | simdShlScalar _ _ _ =>
    exact sameHeavy_setVRegTag _ _ _ _
  | sysReg isRead _ rt =>
    dsimp only [clearInstDestTags]; split
    · exact sameHeavy_setGprTag _ _ _ _
    · exact sameHeavyState_refl _
  | fmovGprVec _ _ _ _ _ _ =>
    dsimp only [clearInstDestTags]; split
    · exact sameHeavy_setVRegTag _ _ _ _
    · exact sameHeavy_setGprTag _ _ _ _
  | simdInsDup _ _ _ _ _ _ =>
    dsimp only [clearInstDestTags]; split
    · exact sameHeavy_setGprTag _ _ _ _
    · exact sameHeavy_setVRegTag _ _ _ _
  | _ => exact sameHeavyState_refl _

private theorem sameHeavy_writeReg64_fs (fs : FastState) (rm : RelocMeta) (r : Reg) (v : BitVec 64) :
    SameHeavyState ⟨fs.writeReg64 r v, rm⟩ ⟨fs, rm⟩ := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st, sg⟩
  cases r with
  | xzr => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sp => dsimp only [FastState.writeReg64]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | gpr idx => dsimp only [FastState.writeReg64]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameHeavy_writeReg_fs (fs : FastState) (rm : RelocMeta) (w : Width) (r : Reg)
    (v : BitVec 64) : SameHeavyState ⟨fs.writeReg w r v, rm⟩ ⟨fs, rm⟩ := by
  cases w <;> exact sameHeavy_writeReg64_fs fs rm r _

private theorem sameHeavy_writeVReg128_fs (fs : FastState) (rm : RelocMeta) (i : BitVec 5)
    (v : BitVec 128) : SameHeavyState ⟨fs.writeVReg128 i v, rm⟩ ⟨fs, rm⟩ := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st, sg⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameHeavy_writeVReg64_fs (fs : FastState) (rm : RelocMeta) (i : BitVec 5)
    (v : BitVec 64) : SameHeavyState ⟨fs.writeVReg64 i v, rm⟩ ⟨fs, rm⟩ :=
  sameHeavy_writeVReg128_fs fs rm i _

private theorem sameHeavy_setPState_fs (fs : FastState) (rm : RelocMeta) (ps : PState) :
    SameHeavyState ⟨fs.setPState ps, rm⟩ ⟨fs, rm⟩ := by
  rcases fs with ⟨rg, sp, pc, ps0, m, tp, fp, bs, bk, ph, ffs, ex, tr, st, sg⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameHeavy_setPC_fs (fs : FastState) (rm : RelocMeta) (pc : BitVec 64) :
    SameHeavyState ⟨fs.setPC pc, rm⟩ ⟨fs, rm⟩ := by
  rcases fs with ⟨rg, sp, pc0, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st, sg⟩
  dsimp only [FastState.setPC]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameHeavy_advancePC_fs (fs : FastState) (rm : RelocMeta) :
    SameHeavyState ⟨fs.advancePC, rm⟩ ⟨fs, rm⟩ :=
  sameHeavy_setPC_fs fs rm _

private theorem sameHeavy_ite_pc_fs (c : Bool) (fs : FastState) (rm : RelocMeta) (pc : BitVec 64) :
    SameHeavyState ⟨if c then fs.setPC pc else fs.advancePC, rm⟩ ⟨fs, rm⟩ := by
  cases c
  · exact sameHeavy_advancePC_fs fs rm
  · exact sameHeavy_setPC_fs fs rm pc

private theorem sameHeavy_applyOptPStateFs (fs : FastState) (rm : RelocMeta) (optPs : Option PState) :
    SameHeavyState ⟨applyOptPStateFs fs optPs, rm⟩ ⟨fs, rm⟩ := by
  cases optPs with
  | none => exact sameHeavyState_refl _
  | some ps => exact sameHeavy_setPState_fs fs rm ps

private theorem sameHeavy_relocAdvancePC (st : RelocState) :
    SameHeavyState (relocAdvancePC st) st :=
  sameHeavy_advancePC_fs st.fs st.rm

private theorem sameHeavy_relocWriteReg64 {st st' : RelocState} {r : Reg} {v : BitVec 64} {t : RegTag}
    (h : relocWriteReg64 st r v t = some st') : SameHeavyState st' st := by
  unfold relocWriteReg64 at h
  cases r with
  | sp =>
    cases t with
    | concrete =>
      injection h with h; subst h
      exact sameHeavy_writeReg64_fs _ _ _ _
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ => cases h
  | xzr | gpr _ =>
    injection h with h; subst h
    exact sameHeavyState_trans (sameHeavy_setGprTag _ _ _ _) (sameHeavy_writeReg64_fs _ _ _ _)

private theorem sameHeavy_relocWriteReg {st st' : RelocState} {w : Width} {r : Reg}
    {v : BitVec 64} {t : RegTag} (h : relocWriteReg st w r v t = some st') :
    SameHeavyState st' st := by
  cases w with
  | W64 => exact sameHeavy_relocWriteReg64 h
  | W32 => exact sameHeavy_relocWriteReg64 h

private theorem sameHeavy_relocWriteVReg128 (st : RelocState) (i : BitVec 5)
    (v : BitVec 128) (t : VRegTag) :
    SameHeavyState (relocWriteVReg128 st i v t) st :=
  sameHeavyState_trans (sameHeavy_setVRegTag _ _ _ _) (sameHeavy_writeVReg128_fs _ _ _ _)

private theorem sameHeavy_relocApplyWriteback {st st' : RelocState} {wb}
    (h : relocApplyWriteback st wb = some st') : SameHeavyState st' st := by
  cases wb with
  | none => injection h with h; subst h; exact sameHeavyState_refl _
  | some p =>
    rcases p with ⟨r, v, t⟩
    exact sameHeavy_relocWriteReg64 h

private theorem sameHeavy_writeGprChecked {st st' : RelocState} {w : Width} {rd : Reg}
    {val : BitVec 64} {t : RegTag} {optPs : Option PState}
    (h : writeGprChecked st w rd val t optPs = some st') : SameHeavyState st' st := by
  unfold writeGprChecked at h
  cases rd with
  | sp =>
    cases t with
    | concrete =>
      injection h with h; subst h
      exact sameHeavyState_trans (sameHeavy_setGprTag _ _ _ _)
        (sameHeavyState_trans (sameHeavy_advancePC_fs _ _)
          (sameHeavyState_trans (sameHeavy_applyOptPStateFs _ _ _) (sameHeavy_writeReg_fs _ _ _ _ _)))
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ => cases h
  | xzr | gpr _ =>
    injection h with h; subst h
    exact sameHeavyState_trans (sameHeavy_setGprTag _ _ _ _)
      (sameHeavyState_trans (sameHeavy_advancePC_fs _ _)
        (sameHeavyState_trans (sameHeavy_applyOptPStateFs _ _ _) (sameHeavy_writeReg_fs _ _ _ _ _)))

/-! ## Load-Only `relocEvalMem` & `relocEvalTaggedAlu` Heavy-State Preservation -/

private theorem sameHeavy_relocExecLdar_load {sz : Arm64.MemWidth} {rn rt : Reg}
    {st st' : RelocState} (heval : relocExecLdarStlr sz true rn rt st = some st') :
    SameHeavyState st' st := by
  unfold relocExecLdarStlr at heval
  simp only [↓reduceIte] at heval
  split at heval; · cases heval
  split at heval; · cases heval
  split at heval; · cases heval
  split at heval; · cases heval
  split at heval; · cases heval
  split at heval; · cases heval
  rename_i st1 hwr
  injection heval with h; subst h
  exact sameHeavyState_trans (sameHeavy_relocAdvancePC _) (sameHeavy_relocWriteReg hwr)

private theorem sameHeavy_relocEvalMem_readOnly {inst : Instr} {st st' : RelocState}
    (hro : isReadOnlyRelocInst inst = true)
    (heval : relocEvalMem inst st = some st') : SameHeavyState st' st := by
  cases inst with
  | ldr w sz signed rt addr =>
    unfold relocEvalMem relocExecLdr at heval; dsimp only at heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    rename_i st1 haw
    split at heval; · cases heval
    rename_i st2 hwr
    injection heval with h; subst h
    exact sameHeavyState_trans (sameHeavy_relocAdvancePC _)
      (sameHeavyState_trans (sameHeavy_relocWriteReg hwr) (sameHeavy_relocApplyWriteback haw))
  | ldp w signed rt1 rt2 addr =>
    unfold relocEvalMem relocExecLdp at heval; dsimp only at heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    rename_i st1 haw
    split at heval; · cases heval
    rename_i st2 hw1
    split at heval; · cases heval
    rename_i st3 hw2
    injection heval with h; subst h
    exact sameHeavyState_trans (sameHeavy_relocAdvancePC _)
      (sameHeavyState_trans (sameHeavy_relocWriteReg hw2)
        (sameHeavyState_trans (sameHeavy_relocWriteReg hw1) (sameHeavy_relocApplyWriteback haw)))
  | ldrSimd sz vt addr =>
    unfold relocEvalMem relocExecLdrSimd at heval; dsimp only at heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    rename_i st1 haw
    injection heval with h; subst h
    exact sameHeavyState_trans (sameHeavy_relocAdvancePC _)
      (sameHeavyState_trans (sameHeavy_relocWriteVReg128 _ _ _ _) (sameHeavy_relocApplyWriteback haw))
  | ldpSimd sz vt1 vt2 addr =>
    unfold relocEvalMem relocExecLdpSimd at heval; dsimp only at heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    split at heval; · cases heval
    rename_i st1 haw
    injection heval with h; subst h
    exact sameHeavyState_trans (sameHeavy_relocAdvancePC _)
      (sameHeavyState_trans (sameHeavy_relocWriteVReg128 _ _ _ _)
        (sameHeavyState_trans (sameHeavy_relocWriteVReg128 _ _ _ _) (sameHeavy_relocApplyWriteback haw)))
  | ldarStlr sz isLoad rn rt =>
    cases isLoad with
    | false => cases hro
    | true => exact sameHeavy_relocExecLdar_load heval
  | ldapr sz rn rt | ldxr sz _ rn rt =>
    exact sameHeavy_relocExecLdar_load heval
  | ldrLit w signed rt offset =>
    unfold relocEvalMem relocExecLdrLit at heval
    cases signed <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at heval
    all_goals (
      split at heval; · cases heval
      split at heval; · cases heval
      split at heval; · cases heval
      split at heval; · cases heval
      rename_i st1 hwr
      injection heval with h; subst h
      exact sameHeavyState_trans (sameHeavy_relocAdvancePC _) (sameHeavy_relocWriteReg hwr))
  | ldrSimdLit sz vt offset =>
    unfold relocEvalMem relocExecLdrSimdLit at heval; dsimp only at heval
    split at heval; · cases heval
    split at heval; · cases heval
    injection heval with h; subst h
    exact sameHeavyState_trans (sameHeavy_relocAdvancePC _) (sameHeavy_relocWriteVReg128 _ _ _ _)
  | str _ _ _ | stp _ _ _ _ | strSimd _ _ _ | stpSimd _ _ _ _
  | stxr _ _ _ _ _ | cas _ _ _ _ _ _ | atomicRmw _ _ _ _ _ _ _ | dcZva _
  | simdLdSt1Single _ _ _ _ _ _ _ _ _ | simdLdSt1Multi _ _ _ _ _ _ _ _
  | simdLdStMulti _ _ _ _ _ _ _ _ | simdLd1r _ _ _ _ _ _ => cases hro
  | _ => cases heval

private theorem sameHeavy_relocEvalTaggedAlu {inst : Instr} {st st' : RelocState}
    (heval : relocEvalTaggedAlu inst st = some st') : SameHeavyState st' st := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    unfold relocEvalTaggedAlu relocEvalAddSubImm at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp] at heval; nomatch heval
      | some p =>
        rw [hp] at heval; dsimp only at heval
        cases op <;> dsimp only at heval
        · exact sameHeavy_writeGprChecked heval
        · exact sameHeavy_writeGprChecked (of_ite_none heval)
        · exact sameHeavy_writeGprChecked heval
        · exact sameHeavy_writeGprChecked (of_ite_none heval)
  | addSubShift w op rd rn rm shift amount =>
    unfold relocEvalTaggedAlu relocEvalAddSubShift at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      cases op <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
      · split at heval
        · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hp] at heval; nomatch heval
          | some _ => rw [hp] at heval; exact sameHeavy_writeGprChecked heval
        · cases shift <;> simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
          · split at heval
            · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
              | none => rw [hp] at heval; nomatch heval
              | some _ => rw [hp] at heval; exact sameHeavy_writeGprChecked heval
            · have heval := of_ite_none heval
              split at heval
              · have := of_ite_none heval; contradiction
              · nomatch heval
          · nomatch heval
          · nomatch heval
          · nomatch heval
      · have heval := of_ite_none heval
        split at heval
        · have := of_ite_none heval; contradiction
        · nomatch heval
      · split at heval
        · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hp] at heval; nomatch heval
          | some _ => rw [hp] at heval; exact sameHeavy_writeGprChecked heval
        · have heval := of_ite_none heval
          split at heval
          · exact sameHeavy_writeGprChecked (of_ite_none heval)
          · nomatch heval
      · have heval := of_ite_none heval
        split at heval
        · exact sameHeavy_writeGprChecked (of_ite_none (of_ite_none heval))
        · nomatch heval
  | addSubExt w op rd rn rm ext amount =>
    unfold relocEvalTaggedAlu relocEvalAddSubExt at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval; have heval := of_ite_none heval
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp] at heval; nomatch heval
      | some _ =>
        rw [hp] at heval; dsimp only at heval
        cases op <;> dsimp only at heval <;> first | contradiction | exact sameHeavy_writeGprChecked heval
  | dataProc3 w op rd rn rm ra =>
    unfold relocEvalTaggedAlu relocEvalDataProc3 at heval
    cases w <;> cases op <;> dsimp only at heval <;> try contradiction
    have heval := of_ite_none heval
    cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 ra) (getGprTag st.rm ra) with
    | none => rw [hp] at heval; nomatch heval
    | some _ => rw [hp] at heval; exact sameHeavy_writeGprChecked heval
  | logicalShift w op rd rn rm shift amount =>
    unfold relocEvalTaggedAlu relocEvalLogicalShift at heval
    cases op <;> cases shift <;> dsimp only at heval <;> try contradiction
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval; have heval := of_ite_none heval
        cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp] at heval; nomatch heval
        | some _ =>
          rw [hp] at heval; dsimp only at heval; have heval := of_ite_none_p heval
          split at heval
          · exact sameHeavy_writeGprChecked heval
          · exact sameHeavy_writeGprChecked (of_ite_none_p heval)
    · have heval := of_ite_none heval
      cases ht : orrShiftTag w (getGprTag st.rm rn) (getGprTag st.rm rm) _ _ _ with
      | none => rw [ht] at heval; nomatch heval
      | some _ => rw [ht] at heval; exact sameHeavy_writeGprChecked heval
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval; have heval := of_ite_none heval
        cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp1] at heval; nomatch heval
        | some _ =>
          cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
          | none => rw [hp1, hp2] at heval; nomatch heval
          | some _ => rw [hp1, hp2] at heval; exact sameHeavy_writeGprChecked (of_ite_none heval)
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval; have heval := of_ite_none heval
        cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp] at heval; nomatch heval
        | some _ => rw [hp] at heval; exact sameHeavy_writeGprChecked (of_ite_none heval)
  | logicalImm w op rd rn mask =>
    unfold relocEvalTaggedAlu relocEvalLogicalImm at heval; dsimp only at heval
    split at heval
    · rename_i st1 htp
      injection heval with h; subst h
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp] at htp; nomatch htp
      | some _ =>
        rw [hp] at htp; dsimp only at htp; have htp := of_ite_none_p htp
        cases op <;> cases w <;> dsimp only at htp <;> (try split at htp) <;> (try split at htp) <;>
          first | contradiction | exact sameHeavy_writeGprChecked htp
    · cases op with
      | AND =>
        cases ht : andMaskTag w (getGprTag st.rm rn) mask with
        | none => rw [ht] at heval; nomatch heval
        | some _ => rw [ht] at heval; exact sameHeavy_writeGprChecked heval
      | ANDS =>
        cases ht : andMaskTag w (getGprTag st.rm rn) mask with
        | none => rw [ht] at heval; nomatch heval
        | some t =>
          rw [ht] at heval; dsimp only at heval
          cases t with
          | concrete => exact sameHeavy_writeGprChecked heval
          | _ => nomatch heval
      | _ => nomatch heval
  | bitfield w op rd rn immr imms =>
    unfold relocEvalTaggedAlu relocEvalBitfield at heval; dsimp only at heval
    cases op <;> cases w <;> dsimp only at heval <;> try contradiction
    · split at heval
      · exact sameHeavy_writeGprChecked heval
      · nomatch heval
    · split at heval
      · exact sameHeavy_writeGprChecked heval
      · nomatch heval
    · split at heval
      · exact sameHeavy_writeGprChecked heval
      · nomatch heval
    · split at heval
      · exact sameHeavy_writeGprChecked heval
      · split at heval
        · exact sameHeavy_writeGprChecked heval
        · split at heval
          · cases htag0 : (getGprTag st.rm rn).getByte 0 with
            | concrete => rw [htag0] at heval; exact sameHeavy_writeGprChecked heval
            | ptrByte _ _ _ =>
              rw [htag0] at heval; dsimp only at heval; split at heval
              · exact sameHeavy_writeGprChecked heval
              · nomatch heval
            | masked _ => rw [htag0] at heval; exact sameHeavy_writeGprChecked heval
          · split at heval
            · cases hp : (getGprTag st.rm rn).asWholePtr st.rm.regions (st.fs.readReg .W64 rn) with
              | none => rw [hp] at heval; nomatch heval
              | some _ =>
                rw [hp] at heval; dsimp only at heval; split at heval
                · exact sameHeavy_writeGprChecked heval
                · nomatch heval
            · nomatch heval
  | condSelect w op rd rn rm cond =>
    unfold relocEvalTaggedAlu relocEvalCondSelect at heval
    cases w <;> cases op <;> dsimp only at heval <;> try contradiction
    · split at heval
      · exact sameHeavy_writeGprChecked heval
      · exact sameHeavy_writeGprChecked heval
    · split at heval
      · exact sameHeavy_writeGprChecked heval
      · split at heval
        · exact sameHeavy_writeGprChecked heval
        · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
          | none => rw [hp] at heval; nomatch heval
          | some _ => rw [hp] at heval; exact sameHeavy_writeGprChecked heval
  | condCompareImm w isSub rn imm5 nzcv cond =>
    unfold relocEvalTaggedAlu relocEvalCondCompareImm at heval; dsimp only at heval
    split at heval
    · injection heval with h; subst h
      exact sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_setPState_fs _ _ _)
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval
        cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp] at heval; nomatch heval
        | some _ =>
          rw [hp] at heval; dsimp only at heval; have heval := of_ite_none heval
          split at heval
          · injection heval with h; subst h
            exact sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_setPState_fs _ _ _)
          · have heval := of_ite_none heval
            injection heval with h; subst h
            exact sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_setPState_fs _ _ _)
  | condCompareReg w isSub rn rm nzcv cond =>
    unfold relocEvalTaggedAlu relocEvalCondCompareReg at heval; dsimp only at heval
    split at heval
    · injection heval with h; subst h
      exact sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_setPState_fs _ _ _)
    · cases w <;> cases isSub <;> dsimp only at heval <;> try contradiction
      cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp1] at heval; nomatch heval
      | some _ =>
        cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
        | none => rw [hp1, hp2] at heval; nomatch heval
        | some _ =>
          rw [hp1, hp2] at heval; dsimp only at heval; have heval := of_ite_none heval
          injection heval with h; subst h
          exact sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_applyOptPStateFs _ _ _)
  | cbz w isNotZero rt offset =>
    unfold relocEvalTaggedAlu relocEvalCbz at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
      | none => rw [hp] at heval; nomatch heval
      | some _ =>
        rw [hp] at heval; dsimp only at heval; have heval := of_ite_none heval
        injection heval with h; subst h; exact sameHeavy_ite_pc_fs _ _ _ _
  | tbz _ isNotZero rt bitPos offset =>
    unfold relocEvalTaggedAlu relocEvalTbz at heval; dsimp only at heval
    cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
    | some _ =>
      rw [hp] at heval; dsimp only at heval; have heval := of_ite_none heval
      injection heval with h; subst h; exact sameHeavy_ite_pc_fs _ _ _ _
    | none =>
      rw [hp] at heval; dsimp only at heval; have heval := of_ite_none (of_ite_none_p heval)
      injection heval with h; subst h; exact sameHeavy_ite_pc_fs _ _ _ _
  | simdThreeSame _ _ _ _ _ _ _ =>
    unfold relocEvalTaggedAlu relocEvalSimdThreeSame at heval; dsimp only at heval; split at heval
    · injection heval with h; subst h
      exact sameHeavyState_trans (sameHeavy_setVRegTag _ _ _ _)
        (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeVReg128_fs _ _ _ _))
    · nomatch heval
  | fmovGprVec _ _ _ _ _ _ =>
    unfold relocEvalTaggedAlu relocEvalFmovGprVec at heval; dsimp only at heval; split at heval
    · injection heval with h; subst h
      exact sameHeavyState_trans (sameHeavy_setGprTag _ _ _ _)
        (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeReg64_fs _ _ _ _))
    · split at heval
      · injection heval with h; subst h
        exact sameHeavyState_trans (sameHeavy_setGprTag _ _ _ _)
          (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeReg64_fs _ _ _ _))
      · split at heval
        · injection heval with h; subst h
          exact sameHeavyState_trans (sameHeavy_setVRegTag _ _ _ _)
            (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeVReg64_fs _ _ _ _))
        · split at heval
          · injection heval with h; subst h
            exact sameHeavyState_trans (sameHeavy_setVRegTag _ _ _ _)
              (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeVReg128_fs _ _ _ _))
          · nomatch heval
  | simdInsDup _ _ _ _ _ _ =>
    unfold relocEvalTaggedAlu relocEvalSimdInsDup at heval; dsimp only at heval; split at heval
    · split at heval
      · injection heval with h; subst h
        exact sameHeavyState_trans (sameHeavy_setVRegTag _ _ _ _)
          (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeVReg128_fs _ _ _ _))
      · split at heval
        · injection heval with h; subst h
          exact sameHeavyState_trans (sameHeavy_setVRegTag _ _ _ _)
            (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeVReg128_fs _ _ _ _))
        · split at heval
          · injection heval with h; subst h
            exact sameHeavyState_trans (sameHeavy_setGprTag _ _ _ _)
              (sameHeavyState_trans (sameHeavy_advancePC_fs _ _) (sameHeavy_writeReg64_fs _ _ _ _))
          · nomatch heval
    · nomatch heval
  | _ => nomatch heval

public section

/-- Both branches produced by `relocForkCbz` share identical heavy state. -/
theorem relocForkCbz_extSameHeavy {inst : Instr} {st st0 st1 : RelocState}
    (hfork : relocForkCbz inst st = some (st0, st1)) : ExtSameHeavyState st0 st1 := by
  unfold relocForkCbz at hfork
  cases inst with
  | cbz _ isNotZero rt offset =>
    cases rt with
    | sp | xzr => cases hfork
    | gpr idx =>
      dsimp only at hfork
      split at hfork
      · cases hfork
      · injection hfork with hp
        have h0 := (Prod.mk.inj hp).1.symm
        have h1 := (Prod.mk.inj hp).2.symm
        subst h0; subst h1
        have hs0 : SameHeavyState { st with fs := if !isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC } st := by
          cases isNotZero
          · exact sameHeavy_setPC_fs _ _ _
          · exact sameHeavy_advancePC_fs _ _
        have hs1 : SameHeavyState { st with fs := if isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC } st := by
          cases isNotZero
          · exact sameHeavy_advancePC_fs _ _
          · exact sameHeavy_setPC_fs _ _ _
        exact extSameHeavyState_of_sameHeavy
          (sameHeavyState_trans hs0 ⟨hs1.1.symm, hs1.2.1.symm, hs1.2.2.1.symm, hs1.2.2.2.1.symm,
            hs1.2.2.2.2.1.symm, hs1.2.2.2.2.2.1.symm, hs1.2.2.2.2.2.2.1.symm,
            hs1.2.2.2.2.2.2.2.1.symm, hs1.2.2.2.2.2.2.2.2.symm⟩)
  | _ => cases hfork

/-- Any read-only instruction evaluated by `relocEvalInst` preserves `ExtSameHeavyState`. -/
theorem relocEvalInst_readOnly_extHeavy {inst : Instr} {st st' : RelocState}
    (hro : isReadOnlyRelocInst inst = true)
    (heval : relocEvalInst inst st = some st') : ExtSameHeavyState st' st := by
  have hnot : inst ≠ .system false 0#16 := fun hsys => by subst hsys; cases hro
  have heval' : (if instInputsConcrete inst st.rm then
      match fastEvalInstPlaced inst st.fs with
      | some fs' => some { fs := fs', rm := clearInstDestTags inst st.rm }
      | none => none
    else
      match relocEvalMem inst st with
      | some st' => some st'
      | none => relocEvalTaggedAlu inst st) = some st' := by
    unfold relocEvalInst at heval
    split at heval
    · exact absurd rfl hnot
    · exact heval
  split at heval'
  · rename_i hconc
    cases hf : fastEvalInstPlaced inst st.fs with
    | none => rw [hf] at heval'; cases heval'
    | some fs' =>
      rw [hf] at heval'; injection heval' with h; subst h
      let s0 : State := FastState.toState st.fs
      have hs0 : st.fs.Agrees s0 := FastState.toState_agrees st.fs
      let prog : Program := { (default : Program) with svc := Arm64.Syscall.standard }
      obtain ⟨s0', hstep0, hag0, _⟩ :=
        Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced.fastEvalInstPlaced_sound
          (prog := prog) rfl hs0 hf
      have hs0'_eq : s0' = execInstPure inst s0 := by
        simpa [Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar.InstStepDet, hnot] using hstep0
      subst hs0'_eq
      have hmem := execInstPure_mem_of_inputsConcrete hconc s0
      have hos := execInstPure_os_eq inst s0
      have hrm := sameHeavy_clearInstDestTags inst fs' st.rm
      refine ⟨
        fun addr => (hag0.mem addr).trans ((congrArg (fun m => m.cells addr) hmem).trans (hs0.mem addr).symm),
        fun addr => congrArg (fun mt => Types.getMemByteTag mt addr) hrm.2.1,
        hrm.2.2.1,
        hrm.2.2.2.1,
        fun q hq => (hag0.fs.1 q hq).trans ((congrArg (fun o => o.fs.entries q) hos).trans (hs0.fs.1 q hq).symm),
        hag0.fs.2.1.trans ((congrArg (fun o => o.fs.stdin) hos).trans hs0.fs.2.1.symm),
        fun fd => (hag0.fs.2.2 fd).trans ((congrArg (fun o => o.fs.fds fd) hos).trans (hs0.fs.2.2 fd).symm),
        hag0.brkStart.trans ((congrArg (·.brkStart) hos).trans hs0.brkStart.symm),
        hag0.brk.trans ((congrArg (·.brk) hos).trans hs0.brk.symm),
        hag0.physMemAvail.trans ((congrArg (·.physMemAvail) hos).trans hs0.physMemAvail.symm),
        hag0.trace.trans ((congrArg (·.trace) hos).trans hs0.trace.symm)⟩
  · cases hm : relocEvalMem inst st with
    | some st1 =>
      rw [hm] at heval'; injection heval' with h; subst h
      exact extSameHeavyState_of_sameHeavy (sameHeavy_relocEvalMem_readOnly hro hm)
    | none =>
      rw [hm] at heval'
      exact extSameHeavyState_of_sameHeavy (sameHeavy_relocEvalTaggedAlu heval')

/-- Any read-only instruction evaluated by `relocEvalInstAbortSig` preserves `ExtSameHeavyState`. -/
theorem relocEvalInstAbortSig_readOnly_extHeavy {inst : Instr} {ast ast' : RelocAbortSigState}
    (hro : isReadOnlyRelocInst inst = true)
    (heval : relocEvalInstAbortSig inst ast = some ast') : ExtSameHeavyState ast'.st ast.st := by
  have hnot : inst ≠ .system false 0#16 := fun hsys => by subst hsys; cases hro
  unfold relocEvalInstAbortSig at heval
  split at heval
  · exact absurd rfl hnot
  · cases hr : relocEvalInst inst ast.st with
    | none => rw [hr] at heval; cases heval
    | some st1 =>
      rw [hr] at heval; injection heval with h; subst h
      exact relocEvalInst_readOnly_extHeavy hro hr

end

end BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy
