/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem
import BugInjection.Proofs.Spec.CliExec.FastEval
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemNeon
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic
import BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase

/-!
# `CellsHavePerm` and `TagsBounded` Preservation for `Reloc.EvalMem` (`Reloc.InvariantsMem`)

Proves `relocEvalMem_preserves_inv` across all 21 relocation-aware memory instruction handlers.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsMem

set_option autoImplicit false

open Arm64 (AddrMode Instr MemWidth Reg SimdMemSize)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastEval (fastSimdStoreRegs)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (MemTags RegTag RelocState getGprTag writeMemRegTag)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (CellsHavePerm RegTagBounded TagsBounded VRegTagBounded regTagBounded_concrete)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr (checkAccessLoc lt_length_of_getElem?_some relocAdvancePC relocApplyWriteback relocRegPtr relocWriteReg relocWriteReg64 relocWriteVReg128)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead (canWrite_step_of_perm relocEvalAddrMode)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite (relocSimdLoadRegs)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemSimd (relocExecLdpSimd relocExecLdrSimd relocExecLdrSimdLit relocExecStpSimd relocExecStrSimd)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemNeon (relocExecSimdLd1r relocExecSimdLdSt1Multi relocExecSimdLdSt1Single relocExecSimdLdStMulti relocPostIdxFinish relocPostIdxFinishPtr relocSimdLoadRegsTagged relocSimdStoreMemTags)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAtomic (casExpected relocExecAtomicRmw relocExecCas relocExecDcZva relocExecLdarStlr relocExecStxr)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem (relocEvalMem relocExecLdp relocExecLdr relocExecLdrLit relocExecStp relocExecStr)
open BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase (
  cellsHavePerm_fastSimdStoreRegs cellsHavePerm_writeSimdSized cellsHavePerm_writeSized
  perm_writeSimdSized_eq perm_writeSized_eq regTagBounded_getGprTag
  regTagBounded_readMemRegTagChecked relocAdvancePC_preserves_inv
  relocApplyWriteback_preserves_inv relocEvalAddrMode_wb_bounded
  relocWriteReg64_preserves_inv relocWriteReg_preserves_inv relocWriteVReg128_preserves_inv
  setMem_mem tagsBounded_clearMemTagLine64 tagsBounded_clearMemTagsLoop_any
  tagsBounded_writeMemRegTag tagsBounded_writeSimdMemVRegTag
  vregTagBounded_concrete vregTagBounded_readSimdMemVRegTagChecked
)

public section

private theorem regTagBounded_ite_read {rm : Types.RelocMeta} (htb : TagsBounded rm)
    (signed : Bool) (ea : BitVec 64) (n : Nat) (v : BitVec 64) :
    RegTagBounded rm.regions.length
      (if signed then .concrete else EvalMemAddr.readMemRegTagChecked rm.regions rm.memTags ea n v) := by
  cases signed
  · exact regTagBounded_readMemRegTagChecked htb ea n v
  · exact regTagBounded_concrete _

private theorem of_not_bang {b : Bool} (h : ¬ (!b) = true) : b = true := by cases b <;> simp_all
private theorem of_not_bang_and {a b : Bool} (h : ¬ (!(a && b)) = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all

private theorem relocApplyWriteback_of_addrMode {st0 st st' : RelocState} {addr : AddrMode}
    {ea : BitVec 64} {bp : Option (Nat × BitVec 64)} {wb : Option (Reg × BitVec 64 × RegTag)}
    (htb0 : TagsBounded st0.rm) (ham : relocEvalAddrMode st0 addr = some (ea, bp, wb))
    (happ : relocApplyWriteback st wb = some st')
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (hreg : st.rm.regions = st0.rm.regions) :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧ st'.rm.regions = st.rm.regions := by
  have hwb := relocEvalAddrMode_wb_bounded htb0 ham
  cases wb with
  | none => exact relocApplyWriteback_preserves_inv hclean htb trivial happ
  | some p =>
    rcases p with ⟨base, newBase, wbTag⟩
    exact relocApplyWriteback_preserves_inv hclean htb (hreg ▸ hwb) happ

private theorem relocSimdLoadRegs_preserves_inv (sz : SimdMemSize) (fm : FastMem) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {st : RelocState},
      CellsHavePerm st.fs.mem → TagsBounded st.rm →
      CellsHavePerm (relocSimdLoadRegs sz fm k vt ea st).fs.mem ∧
      TagsBounded (relocSimdLoadRegs sz fm k vt ea st).rm
  | 0, _, _, _, hclean, htb => ⟨hclean, htb⟩
  | k + 1, vt, ea, st, hclean, htb => by
    have h1 := relocWriteVReg128_preserves_inv vt (fm.readSimdSized sz ea)
      hclean htb (vregTagBounded_concrete _)
    exact relocSimdLoadRegs_preserves_inv sz fm k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) h1.1 h1.2.1

private theorem relocPostIdxFinish_preserves_inv {st0 st1 st' : RelocState}
    {rn : Reg} {postIdx : Bool} {rm : BitVec 5} {ea : BitVec 64} {total : Nat}
    (hclean : CellsHavePerm st1.fs.mem) (htb : TagsBounded st1.rm)
    (hfin : relocPostIdxFinish st0 st1 rn postIdx rm ea total = some st') :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm := by
  unfold relocPostIdxFinish at hfin
  cases postIdx with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfin; subst hfin
    exact relocAdvancePC_preserves_inv hclean htb
  | true =>
    simp only [↓reduceIte] at hfin
    cases hw : relocWriteReg64 st1 rn
        (ea + if rm == 31#5 then BitVec.ofNat 64 total else st0.fs.readReg64 (Reg.fromZRBits rm)) .concrete with
    | none => rw [hw] at hfin; nomatch hfin
    | some st2 =>
      rw [hw] at hfin; injection hfin with hfin; subst hfin
      have h1 := relocWriteReg64_preserves_inv hclean htb (regTagBounded_concrete _) hw
      exact relocAdvancePC_preserves_inv h1.1 h1.2.1

private theorem relocExecLdarStlr_preserves_inv {sz : MemWidth} {isLoad : Bool} {rn rt : Reg}
    {st st' : RelocState} (heval : relocExecLdarStlr sz isLoad rn rt st = some st')
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm := by
  unfold relocExecLdarStlr at heval; dsimp only at heval
  split at heval; · nomatch heval
  cases hrp : relocRegPtr st rn with
  | none => rw [hrp] at heval; nomatch heval
  | some p =>
    rcases p with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
    cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
    | none => rw [hloc] at heval; nomatch heval
    | some _ =>
      rw [hloc] at heval; dsimp only at heval
      split at heval; · nomatch heval
      cases isLoad with
      | true =>
        simp only [↓reduceIte] at heval
        split at heval; · nomatch heval
        cases hw : relocWriteReg st _ rt _ _ with
        | none => rw [hw] at heval; nomatch heval
        | some st1 =>
          rw [hw] at heval; injection heval with heval; subst heval
          have h1 := relocWriteReg_preserves_inv hclean htb
            (regTagBounded_readMemRegTagChecked htb ea sz.bytes _) hw
          exact relocAdvancePC_preserves_inv h1.1 h1.2.1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at heval
        split at heval; · nomatch heval
        rename_i hcw; have hcw' := of_not_bang hcw
        injection heval with heval; subst heval
        have hc1 : CellsHavePerm (st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSized hclean hcw' _
        exact relocAdvancePC_preserves_inv hc1
          (tagsBounded_writeMemRegTag htb ea sz.bytes (regTagBounded_getGprTag htb rt))

/-- Every relocation-aware memory instruction preserves `CellsHavePerm` and `TagsBounded`. -/
theorem relocEvalMem_preserves_inv {inst : Instr} {st st' : RelocState}
    (heval : relocEvalMem inst st = some st')
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm := by
  cases inst with
  | ldr w sz signed rt addr =>
    unfold relocEvalMem relocExecLdr at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        split at heval; · nomatch heval
        cases haw : relocApplyWriteback st wb with
        | none => rw [haw] at heval; nomatch heval
        | some st1 =>
          rw [haw] at heval; dsimp only at heval
          have h1 := relocApplyWriteback_of_addrMode htb ham haw hclean htb rfl
          cases hw : relocWriteReg st1 w rt _ _ with
          | none => rw [hw] at heval; nomatch heval
          | some st2 =>
            rw [hw] at heval; injection heval with heval; subst heval
            have ht : RegTagBounded st1.rm.regions.length (if signed then .concrete else EvalMemAddr.readMemRegTagChecked st.rm.regions st.rm.memTags ea sz.bytes (st.fs.mem.readSized sz signed ea)) := by
              rw [h1.2.2]; exact regTagBounded_ite_read htb signed ea sz.bytes _
            have h2 := relocWriteReg_preserves_inv h1.1 h1.2.1 ht hw
            exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | str sz rt addr =>
    unfold relocEvalMem relocExecStr at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        rename_i hcw; have hcw' := of_not_bang hcw
        have hc1 : CellsHavePerm (st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSized hclean hcw' _
        have htb1 := tagsBounded_writeMemRegTag htb ea sz.bytes (regTagBounded_getGprTag htb rt)
        cases haw : relocApplyWriteback _ wb with
        | none => rw [haw] at heval; nomatch heval
        | some st2 =>
          rw [haw] at heval; injection heval with heval; subst heval
          have h2 := relocApplyWriteback_of_addrMode htb ham haw hc1 htb1 rfl
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | ldp w signed rt1 rt2 addr =>
    unfold relocEvalMem relocExecLdp at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea _ with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        split at heval; · nomatch heval
        cases haw : relocApplyWriteback st wb with
        | none => rw [haw] at heval; nomatch heval
        | some st1 =>
          rw [haw] at heval; dsimp only at heval
          have h1 := relocApplyWriteback_of_addrMode htb ham haw hclean htb rfl
          cases hw1 : relocWriteReg st1 _ rt1 _ _ with
          | none => rw [hw1] at heval; nomatch heval
          | some st2 =>
            rw [hw1] at heval; dsimp only at heval
            have ht1 : RegTagBounded st1.rm.regions.length (if signed then .concrete else EvalMemAddr.readMemRegTagChecked st.rm.regions st.rm.memTags ea (EvalMem.ldpMemWidth w signed).bytes (st.fs.mem.readSized (EvalMem.ldpMemWidth w signed) signed ea)) := by
              rw [h1.2.2]; exact regTagBounded_ite_read htb signed ea _ _
            have h2 := relocWriteReg_preserves_inv h1.1 h1.2.1 ht1 hw1
            cases hw2 : relocWriteReg st2 _ rt2 _ _ with
            | none => rw [hw2] at heval; nomatch heval
            | some st3 =>
              rw [hw2] at heval; injection heval with heval; subst heval
              have ht2 : RegTagBounded st2.rm.regions.length (if signed then .concrete else EvalMemAddr.readMemRegTagChecked st.rm.regions st.rm.memTags (ea + EvalMem.ldpStepBytes w signed) (EvalMem.ldpMemWidth w signed).bytes (st.fs.mem.readSized (EvalMem.ldpMemWidth w signed) signed (ea + EvalMem.ldpStepBytes w signed))) := by
                rw [h2.2.2, h1.2.2]; exact regTagBounded_ite_read htb signed _ _ _
              have h3 := relocWriteReg_preserves_inv h2.1 h2.2.1 ht2 hw2
              exact relocAdvancePC_preserves_inv h3.1 h3.2.1
  | stp w rt1 rt2 addr =>
    unfold relocEvalMem relocExecStp at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea _ with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval
        split at heval; · nomatch heval
        rename_i hcw; obtain ⟨hcw1, hcw2⟩ := of_not_bang_and hcw
        let sz := EvalMem.ldpMemWidth w false; let step := EvalMem.ldpStepBytes w false
        have hc1 := cellsHavePerm_writeSized hclean hcw1 (st.fs.readReg64 rt1)
        have hcw2' : (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt1)).canWrite (ea + step) sz.bytes = true := by
          rw [canWrite_step_of_perm (perm_writeSized_eq st.fs.mem sz ea _)]; exact hcw2
        have hc2 : CellsHavePerm (st.fs.setMem ((st.fs.mem.writeSized sz ea (st.fs.readReg64 rt1)).writeSized sz (ea + step) (st.fs.readReg64 rt2))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSized hc1 hcw2' _
        have htb1 := tagsBounded_writeMemRegTag htb ea sz.bytes (regTagBounded_getGprTag htb rt1)
        have htb2 := tagsBounded_writeMemRegTag htb1 (ea + step) sz.bytes (regTagBounded_getGprTag htb rt2)
        cases haw : relocApplyWriteback _ wb with
        | none => rw [haw] at heval; nomatch heval
        | some st2 =>
          rw [haw] at heval; injection heval with heval; subst heval
          have h2 := relocApplyWriteback_of_addrMode htb ham haw hc2 htb2 rfl
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | ldrSimd sz vt addr =>
    unfold relocEvalMem relocExecLdrSimd at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval
        split at heval; · nomatch heval
        cases haw : relocApplyWriteback st wb with
        | none => rw [haw] at heval; nomatch heval
        | some st1 =>
          rw [haw] at heval; injection heval with heval; subst heval
          have h1 := relocApplyWriteback_of_addrMode htb ham haw hclean htb rfl
          have ht : EvalSyscallAux.VRegTagBounded st1.rm.regions.length
              (EvalMemAddr.readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea sz (st.fs.mem.readSimdSized sz ea)) := by
            rw [h1.2.2]; exact vregTagBounded_readSimdMemVRegTagChecked htb ea sz _
          have h2 := relocWriteVReg128_preserves_inv vt (st.fs.mem.readSimdSized sz ea) h1.1 h1.2.1 ht
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | strSimd sz vt addr =>
    unfold relocEvalMem relocExecStrSimd at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        rename_i hcw; have hcw' := of_not_bang hcw
        have hc1 : CellsHavePerm (st.fs.setMem (st.fs.mem.writeSimdSized sz ea (st.fs.readVReg128 vt))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSimdSized hclean hcw' _
        have htb1 := tagsBounded_writeSimdMemVRegTag htb ea sz (htb.vreg vt)
        cases haw : relocApplyWriteback _ wb with
        | none => rw [haw] at heval; nomatch heval
        | some st2 =>
          rw [haw] at heval; injection heval with heval; subst heval
          have h2 := relocApplyWriteback_of_addrMode htb ham haw hc1 htb1 rfl
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | ldpSimd sz vt1 vt2 addr =>
    unfold relocEvalMem relocExecLdpSimd at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea _ with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        cases haw : relocApplyWriteback st wb with
        | none => rw [haw] at heval; nomatch heval
        | some st1 =>
          rw [haw] at heval; injection heval with heval; subst heval
          let step := EvalMemSimd.simdStepBytes sz
          have h1 := relocApplyWriteback_of_addrMode htb ham haw hclean htb rfl
          have ht1 : EvalSyscallAux.VRegTagBounded st1.rm.regions.length
              (EvalMemAddr.readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea sz (st.fs.mem.readSimdSized sz ea)) := by
            rw [h1.2.2]; exact vregTagBounded_readSimdMemVRegTagChecked htb ea sz _
          have h2 := relocWriteVReg128_preserves_inv vt1 (st.fs.mem.readSimdSized sz ea) h1.1 h1.2.1 ht1
          let st2 := relocWriteVReg128 st1 vt1 (st.fs.mem.readSimdSized sz ea)
            (EvalMemAddr.readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea sz (st.fs.mem.readSimdSized sz ea))
          have ht2 : EvalSyscallAux.VRegTagBounded st2.rm.regions.length
              (EvalMemAddr.readSimdMemVRegTagChecked st.rm.regions st.rm.memTags (ea + step) sz (st.fs.mem.readSimdSized sz (ea + step))) := by
            rw [h2.2.2, h1.2.2]; exact vregTagBounded_readSimdMemVRegTagChecked htb (ea + step) sz _
          have h3 := relocWriteVReg128_preserves_inv (st := st2) vt2 (st.fs.mem.readSimdSized sz (ea + step)) h2.1 h2.2.1 ht2
          exact relocAdvancePC_preserves_inv h3.1 h3.2.1
  | stpSimd sz vt1 vt2 addr =>
    unfold relocEvalMem relocExecStpSimd at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases ham : relocEvalAddrMode st addr with
    | none => rw [ham] at heval; nomatch heval
    | some r1 =>
      rcases r1 with ⟨ea, bp, wb⟩; rw [ham] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea _ with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        rename_i hcw; obtain ⟨hcw1, hcw2⟩ := of_not_bang_and hcw
        let step := EvalMemSimd.simdStepBytes sz
        have hc1 := cellsHavePerm_writeSimdSized hclean hcw1 (st.fs.readVReg128 vt1)
        have hcw2' : (st.fs.mem.writeSimdSized sz ea (st.fs.readVReg128 vt1)).canWrite (ea + step) sz.bytes = true := by
          rw [canWrite_step_of_perm (perm_writeSimdSized_eq st.fs.mem sz ea _)]; exact hcw2
        have hc2 : CellsHavePerm (st.fs.setMem ((st.fs.mem.writeSimdSized sz ea (st.fs.readVReg128 vt1)).writeSimdSized sz (ea + step) (st.fs.readVReg128 vt2))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSimdSized hc1 hcw2' _
        have htb1 := tagsBounded_writeSimdMemVRegTag htb ea sz (htb.vreg vt1)
        have htb2 := tagsBounded_writeSimdMemVRegTag htb1 (ea + step) sz (htb.vreg vt2)
        cases haw : relocApplyWriteback _ wb with
        | none => rw [haw] at heval; nomatch heval
        | some st2 =>
          rw [haw] at heval; injection heval with heval; subst heval
          have h2 := relocApplyWriteback_of_addrMode htb ham haw hc2 htb2 rfl
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | ldarStlr sz isLoad rn rt => exact relocExecLdarStlr_preserves_inv heval hclean htb
  | ldapr sz rn rt => exact relocExecLdarStlr_preserves_inv heval hclean htb
  | ldxr sz _ rn rt => exact relocExecLdarStlr_preserves_inv heval hclean htb
  | stxr sz _ rs rn rt =>
    unfold relocEvalMem relocExecStxr at heval; dsimp only at heval; split at heval; · nomatch heval
    cases hrp : relocRegPtr st rn with
    | none => rw [hrp] at heval; nomatch heval
    | some p =>
      rcases p with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        split at heval; · nomatch heval
        rename_i hcw; have hcw' := of_not_bang hcw
        split at heval
        · cases hw : relocWriteReg _ .W32 rs 1#64 .concrete with
          | none => rw [hw] at heval; nomatch heval
          | some st2 =>
            rw [hw] at heval; injection heval with heval; subst heval
            have h1 := relocWriteReg_preserves_inv (st := { st with fs := { st.fs with exclFails := st.fs.exclFails.tail } }) hclean htb (regTagBounded_concrete _) hw
            exact relocAdvancePC_preserves_inv h1.1 h1.2.1
        · have hc1 : CellsHavePerm (({ st.fs with exclFails := st.fs.exclFails.tail }).setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt))).mem := by
            rw [setMem_mem]; exact cellsHavePerm_writeSized hclean hcw' _
          have htb1 := tagsBounded_writeMemRegTag htb ea sz.bytes (regTagBounded_getGprTag htb rt)
          cases hw : relocWriteReg _ .W32 rs 0#64 .concrete with
          | none => rw [hw] at heval; nomatch heval
          | some st3 =>
            rw [hw] at heval; injection heval with heval; subst heval
            have h1 := relocWriteReg_preserves_inv hc1 htb1 (regTagBounded_concrete _) hw
            exact relocAdvancePC_preserves_inv h1.1 h1.2.1
  | cas sz _ _ rs rn rt =>
    unfold relocEvalMem relocExecCas at heval; dsimp only at heval; split at heval; · nomatch heval
    cases hrp : relocRegPtr st rn with
    | none => rw [hrp] at heval; nomatch heval
    | some p =>
      rcases p with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        split at heval; · nomatch heval
        rename_i hrw; obtain ⟨_, hcw'⟩ := of_not_bang_and hrw; split at heval; · nomatch heval
        have hst1 : CellsHavePerm (if (st.fs.mem.readSized sz false ea == casExpected sz (st.fs.readReg64 rs)) = true
            then ({ fs := st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt)),
                    rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt) } } : RelocState)
            else st).fs.mem ∧
            TagsBounded (if (st.fs.mem.readSized sz false ea == casExpected sz (st.fs.readReg64 rs)) = true
            then ({ fs := st.fs.setMem (st.fs.mem.writeSized sz ea (st.fs.readReg64 rt)),
                    rm := { st.rm with memTags := writeMemRegTag st.rm.memTags ea sz.bytes (getGprTag st.rm rt) } } : RelocState)
            else st).rm := by
          split
          · exact ⟨by rw [setMem_mem]; exact cellsHavePerm_writeSized hclean hcw' _,
              tagsBounded_writeMemRegTag htb ea sz.bytes (regTagBounded_getGprTag htb rt)⟩
          · exact ⟨hclean, htb⟩
        cases hw : relocWriteReg _ _ rs _ .concrete with
        | none => rw [hw] at heval; nomatch heval
        | some st2 =>
          rw [hw] at heval; injection heval with heval; subst heval
          have h2 := relocWriteReg_preserves_inv hst1.1 hst1.2 (regTagBounded_concrete _) hw
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | atomicRmw op sz _ _ rs rn rt =>
    unfold relocEvalMem relocExecAtomicRmw at heval; dsimp only at heval; split at heval; · nomatch heval
    cases hrp : relocRegPtr st rn with
    | none => rw [hrp] at heval; nomatch heval
    | some p =>
      rcases p with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea sz.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        split at heval; · nomatch heval
        rename_i hrw; obtain ⟨_, hcw'⟩ := of_not_bang_and hrw; split at heval; · nomatch heval
        have hc1 : CellsHavePerm (st.fs.setMem (st.fs.mem.writeSized sz ea
            (Arm64.evalAtomicOp op sz (st.fs.mem.readSized sz false ea) (st.fs.readReg64 rs)))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSized hclean hcw' _
        have htb1 := tagsBounded_writeMemRegTag htb ea sz.bytes (regTagBounded_concrete _)
        cases hw : relocWriteReg _ _ rt _ .concrete with
        | none => rw [hw] at heval; nomatch heval
        | some st2 =>
          rw [hw] at heval; injection heval with heval; subst heval
          have h2 := relocWriteReg_preserves_inv hc1 htb1 (regTagBounded_concrete _) hw
          exact relocAdvancePC_preserves_inv h2.1 h2.2.1
  | dcZva rn =>
    unfold relocEvalMem relocExecDcZva at heval; dsimp only at heval
    cases hrp : relocRegPtr st rn with
    | none => rw [hrp] at heval; nomatch heval
    | some p =>
      rcases p with ⟨rnVal, bp⟩; rw [hrp] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm _ (rnVal &&& ~~~63#64) 64 with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        rename_i hcw; have hcw' := of_not_bang hcw; injection heval with heval; subst heval
        have hc1 : CellsHavePerm (st.fs.setMem (fastSimdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 (rnVal &&& ~~~63#64) st.fs.mem)).mem := by
          rw [setMem_mem]; exact cellsHavePerm_fastSimdStoreRegs .Q128 _ 4 0#5 _ hclean hcw'
        exact relocAdvancePC_preserves_inv hc1 (tagsBounded_clearMemTagLine64 htb (rnVal &&& ~~~63#64))
  | ldrLit w signed rt offset =>
    unfold relocEvalMem relocExecLdrLit at heval
    cases signed with
    | true =>
      simp only [↓reduceIte, Bool.true_and] at heval
      cases hloc : checkAccessLoc st.rm none (st.fs.pc + offset) MemWidth.W32.bytes with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
        split at heval; · nomatch heval
        cases hw : relocWriteReg st w rt _ .concrete with
        | none => rw [hw] at heval; nomatch heval
        | some st1 =>
          rw [hw] at heval; injection heval with heval; subst heval
          have h1 := relocWriteReg_preserves_inv hclean htb (regTagBounded_concrete _) hw
          exact relocAdvancePC_preserves_inv h1.1 h1.2.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at heval
      cases w <;> (cases hloc : checkAccessLoc st.rm none (st.fs.pc + offset) _ with
        | none => rw [hloc] at heval; nomatch heval
        | some _ =>
          rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
          cases hw : relocWriteReg st _ rt _ _ with
          | none => rw [hw] at heval; nomatch heval
          | some st1 =>
            rw [hw] at heval; injection heval with heval; subst heval
            have h1 := relocWriteReg_preserves_inv hclean htb (regTagBounded_readMemRegTagChecked htb _ _ _) hw
            exact relocAdvancePC_preserves_inv h1.1 h1.2.1)
  | ldrSimdLit sz vt offset =>
    unfold relocEvalMem relocExecLdrSimdLit at heval; dsimp only at heval
    cases hloc : checkAccessLoc st.rm none (st.fs.pc + offset) sz.bytes with
    | none => rw [hloc] at heval; nomatch heval
    | some _ =>
      rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
      injection heval with heval; subst heval
      let val := st.fs.mem.readSimdSized sz (st.fs.pc + offset)
      have h1 := relocWriteVReg128_preserves_inv vt val hclean htb
        (vregTagBounded_readSimdMemVRegTagChecked htb (st.fs.pc + offset) sz val)
      exact relocAdvancePC_preserves_inv h1.1 h1.2.1
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    unfold relocEvalMem relocExecSimdLdSt1Single at heval; dsimp only at heval
    split at heval; · nomatch heval
    split at heval; · nomatch heval
    set msz : MemWidth :=
      if opcode.extractLsb' 1 2 == 0#2 then .B8 else if opcode.extractLsb' 1 2 == 1#2 then .H16
      else if size.extractLsb' 0 1 == 0#1 then .W32 else .X64
    cases hloc : checkAccessLoc st.rm none (st.fs.readReg64 rn) msz.bytes with
    | none => rw [hloc] at heval; nomatch heval
    | some _ =>
      rw [hloc] at heval; dsimp only at heval
      cases isLoad with
      | true =>
        simp only [↓reduceIte] at heval; split at heval; · nomatch heval
        have h1 := relocWriteVReg128_preserves_inv (st := st) vt
          (Arm64.setSimdLane (st.fs.readVReg128 vt) (msz.bytes * 8)
            (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size)
            ((st.fs.mem.readSized msz false (st.fs.readReg64 rn)).zeroExtend 128))
          hclean htb (vregTagBounded_concrete _)
        exact relocPostIdxFinish_preserves_inv h1.1 h1.2.1 heval
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at heval; split at heval; · nomatch heval
        rename_i hcw; have hcw' := of_not_bang hcw
        have hc1 : CellsHavePerm (st.fs.setMem (st.fs.mem.writeSized msz (st.fs.readReg64 rn)
            ((Arm64.getSimdLane (st.fs.readVReg128 vt) (msz.bytes * 8)
              (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64))).mem := by
          rw [setMem_mem]; exact cellsHavePerm_writeSized hclean hcw' _
        exact relocPostIdxFinish_preserves_inv hc1 (tagsBounded_writeMemRegTag htb _ _ (regTagBounded_concrete _)) heval
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    unfold relocEvalMem relocExecSimdLdSt1Multi at heval; dsimp only at heval
    split at heval; · nomatch heval
    cases hrp : relocRegPtr st rn with
    | none => rw [hrp] at heval; nomatch heval
    | some p =>
      rcases p with ⟨ea, bp⟩; rw [hrp] at heval; dsimp only at heval
      cases hloc : checkAccessLoc st.rm bp ea _ with
      | none => rw [hloc] at heval; nomatch heval
      | some _ =>
        rw [hloc] at heval; dsimp only at heval
        have hbp_lt : ∀ r off, bp = some (r, off) → r < st.rm.regions.length := by
          intro r off hbp; subst hbp; unfold checkAccessLoc at hloc; dsimp only at hloc
          cases hreg : st.rm.regions[r]? with
          | none => rw [hreg] at hloc; nomatch hloc
          | some _ => exact (lt_length_of_getElem?_some hreg).1
        have hpost : ∀ {st1 : RelocState} (hc : CellsHavePerm st1.fs.mem) (ht : TagsBounded st1.rm)
            (_hreg : st1.rm.regions = st.rm.regions),
            relocPostIdxFinishPtr st st1 rn bp postIdx rm ea (nregs * (SimdMemSize.ofQ q).bytes) = some st' →
            CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm := by
          intro st1 hc ht hreg hf
          unfold relocPostIdxFinishPtr at hf
          cases postIdx with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf; subst hf
            exact relocAdvancePC_preserves_inv hc ht
          | true =>
            simp only [↓reduceIte] at hf
            set inc := if rm == 31#5 then BitVec.ofNat 64 (nregs * (SimdMemSize.ofQ q).bytes)
              else st.fs.readReg64 (Reg.fromZRBits rm)
            cases bp with
            | none =>
              dsimp only at hf
              cases hw : relocWriteReg64 st1 rn (ea + inc) .concrete with
              | none => rw [hw] at hf; nomatch hf
              | some st2 =>
                rw [hw] at hf; injection hf with hf; subst hf
                have h1 := relocWriteReg64_preserves_inv hc ht (regTagBounded_concrete _) hw
                exact relocAdvancePC_preserves_inv h1.1 h1.2.1
            | some q =>
              rcases q with ⟨r, off⟩
              dsimp only at hf
              cases hw : relocWriteReg64 st1 rn (ea + inc) (.ptr r (off + inc)) with
              | none => rw [hw] at hf; nomatch hf
              | some st2 =>
                rw [hw] at hf; injection hf with hf; subst hf
                have hnt : RegTagBounded st1.rm.regions.length (.ptr r (off + inc)) := by
                  rw [hreg]; intro j hj; simp [RegTag.getByte, hj, EvalSyscallAux.ByteTagBounded]
                  exact hbp_lt r off rfl
                have h1 := relocWriteReg64_preserves_inv hc ht hnt hw
                exact relocAdvancePC_preserves_inv h1.1 h1.2.1
        cases isLoad with
        | true =>
          simp only [↓reduceIte] at heval; split at heval; · nomatch heval
          have hld : ∀ (k : Nat) (v : BitVec 5) (ea' : BitVec 64) (st1 : RelocState),
              CellsHavePerm st1.fs.mem → TagsBounded st1.rm → st1.rm.regions = st.rm.regions →
              CellsHavePerm (relocSimdLoadRegsTagged (SimdMemSize.ofQ q) st.fs.mem st.rm k v ea' st1).fs.mem ∧
              TagsBounded (relocSimdLoadRegsTagged (SimdMemSize.ofQ q) st.fs.mem st.rm k v ea' st1).rm ∧
              (relocSimdLoadRegsTagged (SimdMemSize.ofQ q) st.fs.mem st.rm k v ea' st1).rm.regions = st.rm.regions := by
            intro k; induction k with
            | zero => intro _ _ _ hc ht hr; exact ⟨hc, ht, hr⟩
            | succ k ih =>
              intro v ea' st1 hc ht hr
              dsimp only [relocSimdLoadRegsTagged]
              have hvt : VRegTagBounded st1.rm.regions.length
                  (EvalMemAddr.readSimdMemVRegTagChecked st.rm.regions st.rm.memTags ea'
                    (SimdMemSize.ofQ q) (st.fs.mem.readSimdSized (SimdMemSize.ofQ q) ea')) := by
                rw [hr]; exact vregTagBounded_readSimdMemVRegTagChecked htb ea' (SimdMemSize.ofQ q) _
              have h1 := relocWriteVReg128_preserves_inv v (st.fs.mem.readSimdSized (SimdMemSize.ofQ q) ea') hc ht hvt
              exact ih _ _ _ h1.1 h1.2.1 (h1.2.2.trans hr)
          have h1 := hld nregs vt ea st hclean htb rfl
          exact hpost h1.1 h1.2.1 h1.2.2 heval
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at heval; split at heval; · nomatch heval
          rename_i hcw; have hcw' := of_not_bang hcw
          have hc1 : CellsHavePerm (st.fs.setMem (fastSimdStoreRegs (SimdMemSize.ofQ q) st.fs.readVReg128 nregs vt ea st.fs.mem)).mem := by
            rw [setMem_mem]; exact cellsHavePerm_fastSimdStoreRegs (SimdMemSize.ofQ q) _ nregs vt _ hclean hcw'
          have hst_tb : ∀ (k : Nat) (v : BitVec 5) (ea' : BitVec 64) (mt : MemTags),
              TagsBounded { st.rm with memTags := mt } →
              TagsBounded { st.rm with memTags := relocSimdStoreMemTags (SimdMemSize.ofQ q) st.rm k v ea' mt } := by
            intro k; induction k with
            | zero => intro _ _ _ ht; exact ht
            | succ k ih =>
              intro v ea' mt ht
              dsimp only [relocSimdStoreMemTags]
              exact ih _ _ _ (tagsBounded_writeSimdMemVRegTag ht ea' (SimdMemSize.ofQ q) (htb.vreg v))
          exact hpost (st1 := {
              fs := st.fs.setMem (fastSimdStoreRegs (SimdMemSize.ofQ q) st.fs.readVReg128 nregs vt ea st.fs.mem)
              rm := { st.rm with memTags := relocSimdStoreMemTags (SimdMemSize.ofQ q) st.rm nregs vt ea st.rm.memTags }
            }) hc1 (hst_tb nregs vt ea st.rm.memTags htb) rfl heval
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    unfold relocEvalMem relocExecSimdLdStMulti at heval; dsimp only at heval
    split at heval; · nomatch heval
    split at heval; · nomatch heval
    cases hloc : checkAccessLoc st.rm none (st.fs.readReg64 rn) _ with
    | none => rw [hloc] at heval; nomatch heval
    | some _ =>
      rw [hloc] at heval; dsimp only at heval
      cases isLoad with
      | true =>
        simp only [↓reduceIte] at heval; split at heval; · nomatch heval
        have hstep : ∀ (st0 : RelocState) (v : BitVec 5) (x : BitVec 128),
            CellsHavePerm st0.fs.mem → TagsBounded st0.rm →
            CellsHavePerm (relocWriteVReg128 st0 v x .concrete).fs.mem ∧
            TagsBounded (relocWriteVReg128 st0 v x .concrete).rm := fun _ v x hc ht =>
          let h := relocWriteVReg128_preserves_inv v x hc ht (vregTagBounded_concrete _); ⟨h.1, h.2.1⟩
        have hif : ∀ (p : Prop) [Decidable p] (st0 : RelocState) (v : BitVec 5) (x : BitVec 128),
            CellsHavePerm st0.fs.mem → TagsBounded st0.rm →
            CellsHavePerm (if p then relocWriteVReg128 st0 v x .concrete else st0).fs.mem ∧
            TagsBounded (if p then relocWriteVReg128 st0 v x .concrete else st0).rm := by
          intro p _ st0 v x hc ht; split
          · exact hstep st0 v x hc ht
          · exact ⟨hc, ht⟩
        have h4 : ∀ v0 v1 v2 v3,
            let st1 := relocWriteVReg128 (relocWriteVReg128 st vt v0 .concrete) (vt + 1#5) v1 .concrete
            let st2 := if selem ≥ 3 then relocWriteVReg128 st1 (vt + 2#5) v2 .concrete else st1
            let st3 := if selem ≥ 4 then relocWriteVReg128 st2 (vt + 3#5) v3 .concrete else st2
            CellsHavePerm st3.fs.mem ∧ TagsBounded st3.rm := fun v0 v1 v2 v3 => by
          have ha := hstep st vt v0 hclean htb
          have hb := hstep _ (vt + 1#5) v1 ha.1 ha.2
          have hc := hif (selem ≥ 3) _ (vt + 2#5) v2 hb.1 hb.2
          exact hif (selem ≥ 4) _ (vt + 3#5) v3 hc.1 hc.2
        exact relocPostIdxFinish_preserves_inv (h4 _ _ _ _).1 (h4 _ _ _ _).2 heval
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at heval; split at heval; · nomatch heval
        rename_i hcw; obtain ⟨hcw1, _⟩ := of_not_bang_and hcw
        have hc1 : CellsHavePerm (st.fs.setMem (fastSimdStoreRegs (SimdMemSize.ofQ q)
            (Arm64.simdInterleaveChunk q size selem vt st.fs.readVReg128) selem vt (st.fs.readReg64 rn) st.fs.mem)).mem := by
          rw [setMem_mem]; exact cellsHavePerm_fastSimdStoreRegs (SimdMemSize.ofQ q) _ selem vt _ hclean hcw1
        exact relocPostIdxFinish_preserves_inv hc1 (tagsBounded_clearMemTagsLoop_any htb _ _) heval
  | simdLd1r q size rn postIdx rm vt =>
    unfold relocEvalMem relocExecSimdLd1r at heval; dsimp only at heval
    split at heval; · nomatch heval
    split at heval; · nomatch heval
    cases hloc : checkAccessLoc st.rm none (st.fs.readReg64 rn) _ with
    | none => rw [hloc] at heval; nomatch heval
    | some _ =>
      rw [hloc] at heval; dsimp only at heval; split at heval; · nomatch heval
      refine relocPostIdxFinish_preserves_inv ?_ ?_ heval
      · exact (relocWriteVReg128_preserves_inv vt _ hclean htb (vregTagBounded_concrete _)).1
      · exact (relocWriteVReg128_preserves_inv vt _ hclean htb (vregTagBounded_concrete _)).2.1
  | _ => nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsMem
