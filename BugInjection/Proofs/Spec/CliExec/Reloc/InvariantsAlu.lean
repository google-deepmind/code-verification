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
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
import BugInjection.Proofs.Spec.CliExec.FastState
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd
import BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase

/-!
# `CellsHavePerm` and `TagsBounded` Preservation for `Reloc.EvalAlu` (`Reloc.InvariantsAlu`)

Proves `relocEvalTaggedAlu_preserves_inv` and `relocForkCbz_preserves_inv`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsAlu

set_option autoImplicit false

open Arm64 (Instr PState Reg Width)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  ByteTag RegTag RelocState getGprTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes (andByteTag bfxilByte0Tag orrByteTag)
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
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (
  ByteTagBounded CellsHavePerm RegTagBounded TagsBounded
  regTagBounded_concrete regTagBounded_ptr tagsBounded_setGprTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase (
  asWholePtr_lt_regions byteTagBounded_concrete regTagBounded_getGprTag regTagBounded_ofBytes
  tagsBounded_setVRegTag vregTagBounded_mkNorm
)

public section

private theorem mem_applyOptPStateFs (fs : FastState) (optPs : Option PState) :
    (applyOptPStateFs fs optPs).mem = fs.mem := by
  cases optPs with
  | none => rfl
  | some ps => cases fs; rfl

private theorem mem_advancePC_fs (fs : FastState) : fs.advancePC.mem = fs.mem := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩
  dsimp only [FastState.advancePC, FastState.setPC]; split <;> rfl

private theorem mem_setPC_fs (fs : FastState) (pc : BitVec 64) : (fs.setPC pc).mem = fs.mem := by
  rcases fs with ⟨rg, sp, _, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩
  dsimp only [FastState.setPC]; split <;> rfl

private theorem mem_writeReg64_fs (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).mem = fs.mem := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩
  cases r with
  | xzr => rfl
  | sp => dsimp only [FastState.writeReg64]; split <;> rfl
  | gpr idx => dsimp only [FastState.writeReg64]; split <;> rfl

private theorem mem_writeReg_fs (fs : FastState) (w : Width) (r : Reg) (v : BitVec 64) :
    (fs.writeReg w r v).mem = fs.mem := by
  cases w <;> exact mem_writeReg64_fs fs r _

private theorem mem_writeVReg128_fs (fs : FastState) (i : BitVec 5) (v : BitVec 128) :
    (fs.writeVReg128 i v).mem = fs.mem := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩; rfl

private theorem writeGprChecked_preserves_inv {st st' : RelocState} {w : Width} {rd : Reg}
    {val : BitVec 64} {t : RegTag} {optPs : Option PState}
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (ht : RegTagBounded st.rm.regions.length t)
    (hw : writeGprChecked st w rd val t optPs = some st') :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm := by
  unfold writeGprChecked at hw
  cases rd with
  | sp =>
    cases t with
    | concrete =>
      injection hw with hw; subst hw
      exact ⟨by rw [mem_advancePC_fs, mem_applyOptPStateFs, mem_writeReg_fs]; exact hclean,
        tagsBounded_setGprTag htb .sp (regTagBounded_concrete _)⟩
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ => nomatch hw
  | xzr =>
    injection hw with hw; subst hw
    exact ⟨by rw [mem_advancePC_fs, mem_applyOptPStateFs, mem_writeReg_fs]; exact hclean,
      tagsBounded_setGprTag htb .xzr ht⟩
  | gpr idx =>
    injection hw with hw; subst hw
    exact ⟨by rw [mem_advancePC_fs, mem_applyOptPStateFs, mem_writeReg_fs]; exact hclean,
      tagsBounded_setGprTag htb (.gpr idx) ht⟩

private theorem andByteTag_bounded {bound : Nat} {bt bt' : ByteTag} {mb : BitVec 8}
    (hbt : ByteTagBounded bound bt) (h : andByteTag bt mb = some bt') :
    ByteTagBounded bound bt' := by
  unfold andByteTag at h
  split at h
  · injection h with h; subst h; trivial
  · split at h
    · injection h with h; subst h; exact hbt
    · cases bt with
      | concrete => injection h with h; subst h; trivial
      | masked _ =>
        dsimp only at h; split at h
        · injection h with h; subst h; trivial
        · nomatch h
      | ptrByte _ _ _ => nomatch h

private theorem orrByteTag_bounded {bound : Nat} {bn bm bt' : ByteTag} {cn cm : BitVec 8}
    (hn : ByteTagBounded bound bn) (hm : ByteTagBounded bound bm)
    (h : orrByteTag bn bm cn cm = some bt') : ByteTagBounded bound bt' := by
  unfold orrByteTag at h
  cases bn <;> cases bm <;> dsimp only at h
  · injection h with h; subst h; trivial
  · split at h; · injection h with h; subst h; exact hm
    · nomatch h
  · split at h; · injection h with h; subst h; exact hm
    · nomatch h
  · split at h; · injection h with h; subst h; exact hn
    · nomatch h
  · split at h; · injection h with h; subst h; exact hn
    · nomatch h
  · nomatch h
  · split at h; · injection h with h; subst h; exact hn
    · nomatch h
  · nomatch h
  · nomatch h

private theorem of_ite_none {α : Type} {c : Bool} {x : Option α} {v : α}
    (h : (if c then x else none) = some v) : x = some v := by
  cases c <;> simp_all

private theorem of_ite_none_p {α : Type} {p : Prop} [Decidable p] {x : Option α} {v : α}
    (h : (if p then x else none) = some v) : x = some v := by
  by_cases hp : p <;> simp_all

private theorem mem_setPState_fs (fs : FastState) (ps : PState) :
    (fs.setPState ps).mem = fs.mem := rfl

private theorem andMaskTag_bounded {bound : Nat} {w : Width} {tn t : RegTag} {mask : BitVec 64}
    (hn : RegTagBounded bound tn) (h : andMaskTag w tn mask = some t) :
    RegTagBounded bound t := by
  have hstep : ∀ (n j : Nat) (hj : j < 8) (bj : ByteTag),
      (if j < n then andByteTag (tn.getByte j) (Types.bv64Byte mask j) else some .concrete) = some bj →
      ByteTagBounded bound bj := fun n j hj bj hbj => by
    split at hbj
    · exact andByteTag_bounded (hn j hj) hbj
    · injection hbj with hbj; subst hbj; trivial
  unfold andMaskTag at h; cases w <;> dsimp only at h <;> split at h <;> try contradiction
  all_goals
    rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
    injection h with h; subst h
    exact regTagBounded_ofBytes (hstep _ 0 (by decide) _ h0) (hstep _ 1 (by decide) _ h1)
      (hstep _ 2 (by decide) _ h2) (hstep _ 3 (by decide) _ h3) (hstep _ 4 (by decide) _ h4)
      (hstep _ 5 (by decide) _ h5) (hstep _ 6 (by decide) _ h6) (hstep _ 7 (by decide) _ h7)

private theorem orrShiftTag_bounded {bound : Nat} {w : Width} {tn tm t : RegTag}
    {x y : BitVec 64} {sh : Nat} (hn : RegTagBounded bound tn) (hm : RegTagBounded bound tm)
    (h : orrShiftTag w tn tm x y sh = some t) : RegTagBounded bound t := by
  have hstep : ∀ (n j : Nat) (hj : j < 8) (bj : ByteTag),
      (if j < n then
        orrByteTag (tn.getByte j) (if j < sh then .concrete else tm.getByte (j - sh))
          (Types.bv64Byte x j) (if j < sh then 0#8 else Types.bv64Byte y (j - sh))
       else some .concrete) = some bj → ByteTagBounded bound bj := fun n j hj bj hbj => by
    split at hbj
    · refine orrByteTag_bounded (hn j hj) ?_ hbj
      split
      · trivial
      · exact hm (j - sh) (by omega)
    · injection hbj with hbj; subst hbj; trivial
  unfold orrShiftTag at h; cases w <;> dsimp only at h <;> split at h <;> try contradiction
  all_goals
    rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
    injection h with h; subst h
    exact regTagBounded_ofBytes (hstep _ 0 (by decide) _ h0) (hstep _ 1 (by decide) _ h1)
      (hstep _ 2 (by decide) _ h2) (hstep _ 3 (by decide) _ h3) (hstep _ 4 (by decide) _ h4)
      (hstep _ 5 (by decide) _ h5) (hstep _ 6 (by decide) _ h6) (hstep _ 7 (by decide) _ h7)

private theorem bfxilByte0Tag_bounded (bound : Nat) (bt : ByteTag) (m : BitVec 8) :
    ByteTagBounded bound (bfxilByte0Tag bt m) := by
  unfold bfxilByte0Tag
  cases bt with
  | concrete => trivial
  | masked _ => dsimp only; split <;> trivial
  | ptrByte _ _ _ => dsimp only; split <;> trivial

private theorem mem_ite_pc {fs : FastState} (hclean : CellsHavePerm fs.mem) (b : Bool) (pc : BitVec 64) :
    CellsHavePerm (if b then fs.setPC pc else fs.advancePC).mem := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_advancePC_fs, mem_setPC_fs] <;> exact hclean

/-- Every tagged non-memory ALU instruction preserves `CellsHavePerm` and `TagsBounded`. -/
theorem relocEvalTaggedAlu_preserves_inv {inst : Instr} {st st' : RelocState}
    (heval : relocEvalTaggedAlu inst st = some st')
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    unfold relocEvalTaggedAlu relocEvalAddSubImm at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp] at heval; nomatch heval
      | some p =>
        rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
        have hr := asWholePtr_lt_regions (regTagBounded_getGprTag htb rn) hp
        cases op <;> dsimp only at heval
        · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) heval
        · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) (of_ite_none heval)
        · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) heval
        · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) (of_ite_none heval)
  | addSubShift w op rd rn rm shift amount =>
    unfold relocEvalTaggedAlu relocEvalAddSubShift at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      cases op <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
      · split at heval
        · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hp] at heval; nomatch heval
          | some p =>
            rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
            exact writeGprChecked_preserves_inv hclean htb
              (regTagBounded_ptr (asWholePtr_lt_regions (regTagBounded_getGprTag htb rn) hp) _) heval
        · cases shift <;> simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
          · split at heval
            · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
              | none => rw [hp] at heval; nomatch heval
              | some p =>
                rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
                exact writeGprChecked_preserves_inv hclean htb
                  (regTagBounded_ptr (asWholePtr_lt_regions (regTagBounded_getGprTag htb rm) hp) _) heval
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
          | some p =>
            rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
            exact writeGprChecked_preserves_inv hclean htb
              (regTagBounded_ptr (asWholePtr_lt_regions (regTagBounded_getGprTag htb rn) hp) _) heval
        · have heval := of_ite_none heval
          split at heval
          · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) (of_ite_none heval)
          · nomatch heval
      · have heval := of_ite_none heval
        split at heval
        · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) (of_ite_none (of_ite_none heval))
        · nomatch heval
  | addSubExt w op rd rn rm ext amount =>
    unfold relocEvalTaggedAlu relocEvalAddSubExt at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval; have heval := of_ite_none heval
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp] at heval; nomatch heval
      | some p =>
        rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
        have hr := asWholePtr_lt_regions (regTagBounded_getGprTag htb rn) hp
        cases op <;> dsimp only at heval <;>
          first | contradiction | exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) heval
  | dataProc3 w op rd rn rm ra =>
    unfold relocEvalTaggedAlu relocEvalDataProc3 at heval
    cases w <;> cases op <;> dsimp only at heval <;> try contradiction
    have heval := of_ite_none heval
    cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 ra) (getGprTag st.rm ra) with
    | none => rw [hp] at heval; nomatch heval
    | some p =>
      rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
      exact writeGprChecked_preserves_inv hclean htb
        (regTagBounded_ptr (asWholePtr_lt_regions (regTagBounded_getGprTag htb ra) hp) _) heval
  | logicalShift w op rd rn rm shift amount =>
    unfold relocEvalTaggedAlu relocEvalLogicalShift at heval
    cases op <;> cases shift <;> dsimp only at heval <;> try contradiction
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval; have heval := of_ite_none heval
        cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp] at heval; nomatch heval
        | some p =>
          rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
          have heval := of_ite_none_p heval
          have hr := asWholePtr_lt_regions (regTagBounded_getGprTag htb rn) hp
          split at heval
          · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) heval
          · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) (of_ite_none_p heval)
    · have heval := of_ite_none heval
      cases ht : orrShiftTag w (getGprTag st.rm rn) (getGprTag st.rm rm) _ _ _ with
      | none => rw [ht] at heval; nomatch heval
      | some t =>
        rw [ht] at heval; dsimp only at heval
        exact writeGprChecked_preserves_inv hclean htb
          (orrShiftTag_bounded (regTagBounded_getGprTag htb rn) (regTagBounded_getGprTag htb rm) ht) heval
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval; have heval := of_ite_none heval
        cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp1] at heval; nomatch heval
        | some p1 =>
          cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
          | none => rw [hp1, hp2] at heval; nomatch heval
          | some p2 =>
            rw [hp1, hp2] at heval; dsimp only at heval
            exact writeGprChecked_preserves_inv hclean htb
              (fun j hj => by match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial) (of_ite_none heval)
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval; have heval := of_ite_none heval
        cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp] at heval; nomatch heval
        | some p =>
          rw [hp] at heval; dsimp only at heval
          exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) (of_ite_none heval)
  | logicalImm w op rd rn mask =>
    unfold relocEvalTaggedAlu relocEvalLogicalImm at heval; dsimp only at heval
    split at heval
    · rename_i st1 htp
      injection heval with h; subst h
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp] at htp; nomatch htp
      | some p =>
        rcases p with ⟨r, off⟩; rw [hp] at htp; dsimp only at htp
        have htp := of_ite_none_p htp
        have hr := asWholePtr_lt_regions (regTagBounded_getGprTag htb rn) hp
        cases op <;> cases w <;> dsimp only at htp <;> (try split at htp) <;> (try split at htp) <;>
          first
          | contradiction
          | exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) htp
          | exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ptr hr _) htp
    · cases op with
      | AND =>
        cases ht : andMaskTag w (getGprTag st.rm rn) mask with
        | none => rw [ht] at heval; nomatch heval
        | some t =>
          rw [ht] at heval; dsimp only at heval
          exact writeGprChecked_preserves_inv hclean htb (andMaskTag_bounded (regTagBounded_getGprTag htb rn) ht) heval
      | ANDS =>
        cases ht : andMaskTag w (getGprTag st.rm rn) mask with
        | none => rw [ht] at heval; nomatch heval
        | some t =>
          rw [ht] at heval; dsimp only at heval
          cases t with
          | concrete => exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) heval
          | _ => nomatch heval
      | _ => nomatch heval
  | bitfield w op rd rn immr imms =>
    unfold relocEvalTaggedAlu relocEvalBitfield at heval; dsimp only at heval
    have hn := regTagBounded_getGprTag htb rn; have hd := regTagBounded_getGprTag htb rd
    cases op <;> cases w <;> dsimp only at heval <;> try contradiction
    · split at heval
      · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ofBytes
          (bfxilByte0Tag_bounded _ _ _) (hd 1 (by decide)) (hd 2 (by decide)) (hd 3 (by decide))
          (byteTagBounded_concrete _) (byteTagBounded_concrete _) (byteTagBounded_concrete _) (byteTagBounded_concrete _)) heval
      · nomatch heval
    · split at heval
      · have hb : ∀ j < 8, ByteTagBounded st.rm.regions.length
            (if ((64 - immr % 64) / 8) ≤ j && j < ((64 - immr % 64) / 8) + ((imms % 64 + 1) / 8) then
              (getGprTag st.rm rn).getByte (j - (64 - immr % 64) / 8) else (getGprTag st.rm rd).getByte j) := by
          intro j hj; split
          · exact hn _ (by omega)
          · exact hd j hj
        exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ofBytes
          (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
          (hb 4 (by decide)) (hb 5 (by decide)) (hb 6 (by decide)) (hb 7 (by decide))) heval
      · nomatch heval
    · split at heval
      · have hb : ∀ j < 4, ByteTagBounded st.rm.regions.length
            (if j + immr % 32 / 8 < 4 then (getGprTag st.rm rn).getByte (j + immr % 32 / 8) else .concrete) := by
          intro j hj; split
          · exact hn _ (by omega)
          · trivial
        exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ofBytes
          (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
          (byteTagBounded_concrete _) (byteTagBounded_concrete _) (byteTagBounded_concrete _) (byteTagBounded_concrete _)) heval
      · nomatch heval
    · split at heval
      · have hb : ∀ j < 8, ByteTagBounded st.rm.regions.length
            (if j + immr % 64 / 8 < 8 then (getGprTag st.rm rn).getByte (j + immr % 64 / 8) else .concrete) := by
          intro j hj; split
          · exact hn _ (by omega)
          · trivial
        exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ofBytes
          (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
          (hb 4 (by decide)) (hb 5 (by decide)) (hb 6 (by decide)) (hb 7 (by decide))) heval
      · split at heval
        · have hb : ∀ j < 8, ByteTagBounded st.rm.regions.length
              (if j < (64 - immr % 64) / 8 then .concrete else (getGprTag st.rm rn).getByte (j - (64 - immr % 64) / 8)) := by
            intro j hj; split
            · trivial
            · exact hn _ (by omega)
          exact writeGprChecked_preserves_inv hclean htb (regTagBounded_ofBytes
            (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
            (hb 4 (by decide)) (hb 5 (by decide)) (hb 6 (by decide)) (hb 7 (by decide))) heval
        · split at heval
          · cases htag0 : (getGprTag st.rm rn).getByte 0 with
            | concrete =>
              rw [htag0] at heval
              exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) heval
            | ptrByte r off lane =>
              rw [htag0] at heval; dsimp only at heval
              split at heval
              · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) heval
              · nomatch heval
            | masked m =>
              rw [htag0] at heval; dsimp only at heval
              refine writeGprChecked_preserves_inv hclean htb ?_ heval
              split
              · exact regTagBounded_concrete _
              · intro j hj; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial
          · split at heval
            · cases hp : (getGprTag st.rm rn).asWholePtr st.rm.regions (st.fs.readReg .W64 rn) with
              | none => rw [hp] at heval; nomatch heval
              | some p =>
                rw [hp] at heval; dsimp only at heval
                split at heval
                · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) heval
                · nomatch heval
            · nomatch heval
  | condSelect w op rd rn rm cond =>
    unfold relocEvalTaggedAlu relocEvalCondSelect at heval
    cases w <;> cases op <;> dsimp only at heval <;> try contradiction
    · split at heval
      · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_getGprTag htb rn) heval
      · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_getGprTag htb rm) heval
    · split at heval
      · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_getGprTag htb rn) heval
      · split at heval
        · exact writeGprChecked_preserves_inv hclean htb (regTagBounded_concrete _) heval
        · cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
          | none => rw [hp] at heval; nomatch heval
          | some p =>
            rcases p with ⟨r, off⟩; rw [hp] at heval; dsimp only at heval
            exact writeGprChecked_preserves_inv hclean htb
              (regTagBounded_ptr (asWholePtr_lt_regions (regTagBounded_getGprTag htb rm) hp) _) heval
  | condCompareImm w isSub rn imm5 nzcv cond =>
    unfold relocEvalTaggedAlu relocEvalCondCompareImm at heval; dsimp only at heval
    split at heval
    · injection heval with h; subst h; exact ⟨by rw [mem_advancePC_fs, mem_setPState_fs]; exact hclean, htb⟩
    · cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval
        cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp] at heval; nomatch heval
        | some _ =>
          rw [hp] at heval; dsimp only at heval; have heval := of_ite_none heval
          split at heval
          · injection heval with h; subst h; exact ⟨by rw [mem_advancePC_fs, mem_setPState_fs]; exact hclean, htb⟩
          · have heval := of_ite_none heval
            injection heval with h; subst h; exact ⟨by rw [mem_advancePC_fs, mem_setPState_fs]; exact hclean, htb⟩
  | condCompareReg w isSub rn rm nzcv cond =>
    unfold relocEvalTaggedAlu relocEvalCondCompareReg at heval; dsimp only at heval
    split at heval
    · injection heval with h; subst h; exact ⟨by rw [mem_advancePC_fs, mem_setPState_fs]; exact hclean, htb⟩
    · cases w <;> cases isSub <;> dsimp only at heval <;> try contradiction
      cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hp1] at heval; nomatch heval
      | some p1 =>
        cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
        | none => rw [hp1, hp2] at heval; nomatch heval
        | some p2 =>
          rw [hp1, hp2] at heval; dsimp only at heval; have heval := of_ite_none heval
          injection heval with h; subst h; exact ⟨by rw [mem_advancePC_fs, mem_applyOptPStateFs]; exact hclean, htb⟩
  | cbz w isNotZero rt offset =>
    unfold relocEvalTaggedAlu relocEvalCbz at heval; cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval
      cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
      | none => rw [hp] at heval; nomatch heval
      | some _ =>
        rw [hp] at heval; dsimp only at heval; have heval := of_ite_none heval
        injection heval with h; subst h; exact ⟨mem_ite_pc hclean _ _, htb⟩
  | tbz _ isNotZero rt bitPos offset =>
    unfold relocEvalTaggedAlu relocEvalTbz at heval; dsimp only at heval
    cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
    | some _ =>
      rw [hp] at heval; dsimp only at heval; have heval := of_ite_none heval
      injection heval with h; subst h; exact ⟨mem_ite_pc hclean _ _, htb⟩
    | none =>
      rw [hp] at heval; dsimp only at heval; have heval := of_ite_none (of_ite_none_p heval)
      injection heval with h; subst h; exact ⟨mem_ite_pc hclean _ _, htb⟩
  | simdThreeSame q u size rm opcode rn rd =>
    unfold relocEvalTaggedAlu relocEvalSimdThreeSame at heval; dsimp only at heval; split at heval
    · injection heval with h; subst h
      exact ⟨by rw [mem_advancePC_fs, mem_writeVReg128_fs]; exact hclean, tagsBounded_setVRegTag htb rd (htb.vreg rn)⟩
    · nomatch heval
  | fmovGprVec sf ftype rmode opcode rn rd =>
    unfold relocEvalTaggedAlu relocEvalFmovGprVec at heval; dsimp only at heval; split at heval
    · injection heval with h; subst h
      exact ⟨by rw [mem_advancePC_fs, mem_writeReg64_fs]; exact hclean, tagsBounded_setGprTag htb _ (htb.vreg rn).1⟩
    · split at heval
      · injection heval with h; subst h
        exact ⟨by rw [mem_advancePC_fs, mem_writeReg64_fs]; exact hclean, tagsBounded_setGprTag htb _ (htb.vreg rn).2⟩
      · split at heval
        · injection heval with h; subst h
          exact ⟨by rw [mem_advancePC_fs, FastState.writeVReg64, mem_writeVReg128_fs]; exact hclean,
            tagsBounded_setVRegTag htb rd (vregTagBounded_mkNorm (regTagBounded_getGprTag htb _) (regTagBounded_concrete _))⟩
        · split at heval
          · injection heval with h; subst h
            exact ⟨by rw [mem_advancePC_fs, mem_writeVReg128_fs]; exact hclean,
              tagsBounded_setVRegTag htb rd (vregTagBounded_mkNorm (htb.vreg rd).1 (regTagBounded_getGprTag htb _))⟩
          · nomatch heval
  | simdInsDup q op imm5 imm4 rn rd =>
    unfold relocEvalTaggedAlu relocEvalSimdInsDup at heval; dsimp only at heval; split at heval
    · split at heval
      · injection heval with h; subst h
        have ht := regTagBounded_getGprTag htb (Reg.fromZRBits rn)
        exact ⟨by rw [mem_advancePC_fs, mem_writeVReg128_fs]; exact hclean,
          tagsBounded_setVRegTag htb rd (vregTagBounded_mkNorm ht ht)⟩
      · split at heval
        · injection heval with h; subst h
          have ht := regTagBounded_getGprTag htb (Reg.fromZRBits rn)
          refine ⟨by rw [mem_advancePC_fs, mem_writeVReg128_fs]; exact hclean, tagsBounded_setVRegTag htb rd ?_⟩
          split
          · exact vregTagBounded_mkNorm (htb.vreg rd).1 ht
          · exact vregTagBounded_mkNorm ht (htb.vreg rd).2
        · split at heval
          · injection heval with h; subst h
            refine ⟨by rw [mem_advancePC_fs, mem_writeReg64_fs]; exact hclean, tagsBounded_setGprTag htb _ ?_⟩
            split
            · exact (htb.vreg rn).2
            · exact (htb.vreg rn).1
          · nomatch heval
    · nomatch heval
  | _ => nomatch heval

/-- Both branches produced by `relocForkCbz` preserve `CellsHavePerm` and `TagsBounded`. -/
theorem relocForkCbz_preserves_inv {inst : Instr} {st st0 st1 : RelocState}
    (hfork : relocForkCbz inst st = some (st0, st1))
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) :
    CellsHavePerm st0.fs.mem ∧ TagsBounded st0.rm ∧
    CellsHavePerm st1.fs.mem ∧ TagsBounded st1.rm := by
  unfold relocForkCbz at hfork
  cases inst with
  | cbz _ isNotZero rt offset =>
    cases rt with
    | sp | xzr => nomatch hfork
    | gpr idx =>
      dsimp only at hfork; split at hfork
      · nomatch hfork
      · injection hfork with hp
        have h0 : st0 = { st with fs := if !isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC } := (Prod.mk.inj hp).1.symm
        have h1 : st1 = { st with fs := if isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC } := (Prod.mk.inj hp).2.symm
        subst h0 h1
        exact ⟨mem_ite_pc hclean _ _, htb, mem_ite_pc hclean _ _, htb⟩
  | _ => nomatch hfork

end

end BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsAlu
