/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore

/-!
# Tagged Arithmetic ALU Evaluators (`Reloc.EvalAluArith`)

Shared checked-write helpers (`applyOptPStateFs`, `writeGprChecked`, `writeGprChecked_sound`,
`trunc32_zeroExtend_trunc32`) and per-instruction tagged evaluators + soundness theorems for
`addSubImm`, `addSubShift`, `addSubExt`, and `dataProc3`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith

public section

set_option autoImplicit false

open Arm64 (
  AddSubOp CpuState DataProc3Op ExtendType PState Reg ShiftType State Width evalAddSub
  execAddSubExt execAddSubImm execAddSubShift execDataProc3 extendVal shift64 shiftVal
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RegTag RelocAgrees RelocState getGprTag regTag_agrees_concrete_iff regTag_agrees_ptr_iff
  setGprTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore (
  addWithCarry64_add_val addWithCarry64_ptr_adds addWithCarry64_ptr_subs
  addWithCarry64_same_base_subs addWithCarry64_sub_val env_ptr_toNat_bounds relocAgrees_advancePC
  relocAgrees_applyOptPState relocAgrees_readReg64_asWholePtr relocAgrees_readReg64_concrete
  relocAgrees_writeReg
)

/-! ## Shared Checked-Write & Width Helpers -/

@[expose] def applyOptPStateFs (fs : FastState) (optPs : Option PState) : FastState :=
  match optPs with | some ps => fs.setPState ps | none => fs

@[expose] def writeGprChecked (st : RelocState) (w : Width) (rd : Reg) (val : BitVec 64)
    (t : RegTag) (optPs : Option PState := none) : Option RelocState :=
  match rd, t with
  | .sp, .concrete =>
    some { fs := (applyOptPStateFs (st.fs.writeReg w .sp val) optPs).advancePC
         , rm := setGprTag st.rm .sp .concrete }
  | .sp, _ => none
  | _, _ =>
    some { fs := (applyOptPStateFs (st.fs.writeReg w rd val) optPs).advancePC
         , rm := setGprTag st.rm rd t }

theorem bv64_add_sub_assoc (a b c : BitVec 64) : (a + b) - c = a + (b - c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]; omega

theorem writeGprChecked_sound {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    {w : Width} {rd : Reg} {canonVal realVal : BitVec 64} {t : RegTag} {optPs : Option PState}
    (hag : RelocAgrees st env s)
    (ht : RegTag.Agrees env
      (match w with | .W32 => (canonVal.truncate 32).zeroExtend 64 | .W64 => canonVal)
      (match w with | .W32 => (realVal.truncate 32).zeroExtend 64 | .W64 => realVal) t)
    (hw : writeGprChecked st w rd canonVal t optPs = some st') :
    RelocAgrees st' env
      ((match optPs with | some ps => (s.writeReg w rd realVal).setPState ps
                         | none => s.writeReg w rd realVal).advancePC) := by
  cases rd with
  | sp =>
    cases t with
    | concrete =>
      injection hw with hst; subst hst
      exact relocAgrees_advancePC (relocAgrees_applyOptPState
        (relocAgrees_writeReg hag w .sp canonVal realVal .concrete ht (fun _ => rfl)) optPs)
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ => nomatch hw
  | xzr =>
    injection hw with hst; subst hst
    exact relocAgrees_advancePC (relocAgrees_applyOptPState
      (relocAgrees_writeReg hag w .xzr canonVal realVal t ht (by nofun)) optPs)
  | gpr idx =>
    injection hw with hst; subst hst
    exact relocAgrees_advancePC (relocAgrees_applyOptPState
      (relocAgrees_writeReg hag w (.gpr idx) canonVal realVal t ht (by nofun)) optPs)

theorem trunc32_zeroExtend_trunc32 (a : BitVec 64) :
    ((a.truncate 32).zeroExtend 64).truncate 32 = a.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
    show i < 64 by omega, decide_true, Bool.true_and]

/-! ## `addSubImm` -/

@[expose] def relocEvalAddSubImm (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (st : RelocState) : Option RelocState :=
  match w with
  | .W32 => none
  | .W64 =>
    let x := st.fs.readReg64 rn
    let imm : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
    match RegTag.asWholePtr st.rm.regions x (getGprTag st.rm rn) with
    | some (r, off) =>
      match op with
      | .ADD => writeGprChecked st .W64 rd (x + imm) (.ptr r (off + imm))
      | .SUB => writeGprChecked st .W64 rd (x - imm) (.ptr r (off - imm))
      | .ADDS =>
        if r < st.rm.regions.length && off.toNat < 2 ^ 32 && imm.toNat > 0 then
          writeGprChecked st .W64 rd (x + imm) (.ptr r (off + imm))
            (some { n := false, z := false, c := false, v := false })
        else none
      | .SUBS =>
        if r < st.rm.regions.length && off.toNat < 2 ^ 32 && imm.toNat < Arm64.MMAP_MIN_ADDR then
          writeGprChecked st .W64 rd (x - imm) (.ptr r (off - imm))
            (some { n := false, z := false, c := true, v := false })
        else none
    | none => none

theorem relocEvalAddSubImm_sound {w : Width} {op : AddSubOp} {rd rn : Reg}
    {imm12 : BitVec 12} {shift12 : Bool} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalAddSubImm w op rd rn imm12 shift12 st = some st') :
    RelocAgrees st' env (execAddSubImm w op rd rn imm12 shift12 s) := by
  cases w with
  | W32 => nomatch heval
  | W64 =>
    unfold relocEvalAddSubImm at heval; dsimp only at heval
    cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
    | none => rw [hptr] at heval; nomatch heval
    | some p =>
      rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
      have hrn := relocAgrees_readReg64_asWholePtr hag hptr
      set imm : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
      have himm_lt : imm.toNat < 2 ^ 24 := by
        dsimp only [imm]; cases shift12
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.toNat_setWidth]
          have := imm12.isLt; omega
        · simp only [↓reduceIte, BitVec.zeroExtend, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
          have := imm12.isLt; omega
      cases op with
      | ADD =>
        dsimp only at heval
        simp only [execAddSubImm, evalAddSub, CpuState.readReg, hrn, Bool.false_eq_true, ↓reduceIte,
          addWithCarry64_add_val]
        exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (BitVec.add_assoc _ _ _)) heval
      | SUB =>
        dsimp only at heval
        simp only [execAddSubImm, evalAddSub, CpuState.readReg, hrn, ↓reduceIte,
          addWithCarry64_sub_val]
        exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (bv64_add_sub_assoc _ _ _)) heval
      | ADDS =>
        dsimp only at heval
        split at heval
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ⟨_, hlo, hhi⟩ := env_ptr_toNat_bounds hag.regionsValid hag.envValid hc.1.1 hc.1.2
          have hadd := addWithCarry64_ptr_adds hlo hhi himm_lt
          dsimp only [imm] at hadd
          simp only [execAddSubImm, evalAddSub, CpuState.readReg, hrn, Bool.false_eq_true,
            ↓reduceIte, hadd]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (BitVec.add_assoc _ _ _)) heval
        · nomatch heval
      | SUBS =>
        dsimp only at heval
        split at heval
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ⟨_, hlo, hhi⟩ := env_ptr_toNat_bounds hag.regionsValid hag.envValid hc.1.1 hc.1.2
          have hsub := addWithCarry64_ptr_subs hlo hhi hc.2
          dsimp only [imm] at hsub
          simp only [execAddSubImm, evalAddSub, CpuState.readReg, hrn, ↓reduceIte, hsub]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (bv64_add_sub_assoc _ _ _)) heval
        · nomatch heval

/-! ## `addSubShift` -/

@[expose] def relocEvalAddSubShift (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) (st : RelocState) : Option RelocState :=
  match w with
  | .W32 => none
  | .W64 =>
    let x := st.fs.readReg64 rn
    let y := st.fs.readReg64 rm
    let tn := getGprTag st.rm rn
    let tm := getGprTag st.rm rm
    if tm == .concrete && (match op with | .ADD | .SUB => true | _ => false) then
      match RegTag.asWholePtr st.rm.regions x tn with
      | some (r, off) =>
        let rmv := shiftVal .W64 y shift amount
        match op with
        | .ADD => writeGprChecked st .W64 rd (x + rmv) (.ptr r (off + rmv))
        | .SUB => writeGprChecked st .W64 rd (x - rmv) (.ptr r (off - rmv))
        | _ => none
      | none => none
    else if tn == .concrete && (match op, shift with | .ADD, .LSL => amount == 0 | _, _ => false) then
      match RegTag.asWholePtr st.rm.regions y tm with
      | some (r, off) => writeGprChecked st .W64 rd (x + y) (.ptr r (x + off))
      | none => none
    else if (match shift with | .LSL => amount == 0 | _ => false) then
      match RegTag.asWholePtr st.rm.regions x tn, RegTag.asWholePtr st.rm.regions y tm with
      | some (r1, o1), some (r2, o2) =>
        if r1 == r2 then
          match op with
          | .SUB => writeGprChecked st .W64 rd (o1 - o2) .concrete
          | .SUBS =>
            if r1 < st.rm.regions.length && o1.toNat < 2 ^ 32 && o2.toNat < 2 ^ 32 then
              let (res, optPs) := evalAddSub .W64 .SUBS o1 o2 none
              writeGprChecked st .W64 rd res .concrete optPs
            else none
          | _ => none
        else none
      | _, _ => none
    else none

theorem relocEvalAddSubShift_sound {w : Width} {op : AddSubOp} {rd rn rm : Reg}
    {shift : ShiftType} {amount : Nat} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalAddSubShift w op rd rn rm shift amount st = some st') :
    RelocAgrees st' env (execAddSubShift w op rd rn rm shift amount s) := by
  cases w with
  | W32 => nomatch heval
  | W64 =>
    unfold relocEvalAddSubShift at heval; dsimp only at heval
    cases op with
    | ADDS =>
      dsimp only at heval
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
      cases shift with
      | LSR | ASR | ROR => simp only [Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
      | LSL =>
        dsimp only at heval
        split at heval
        · split at heval
          · split at heval <;> nomatch heval
          · nomatch heval
        · nomatch heval
    | ADD =>
      dsimp only at heval
      simp only [Bool.and_true] at heval
      split at heval
      · rename_i htm_b; have hrm := relocAgrees_readReg64_concrete hag (beq_iff_eq.mp htm_b)
        cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hptr] at heval; nomatch heval
        | some p =>
          rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
          have hrn := relocAgrees_readReg64_asWholePtr hag hptr
          simp only [execAddSubShift, evalAddSub, CpuState.readReg, hrn, hrm, Bool.false_eq_true,
            ↓reduceIte, addWithCarry64_add_val]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (BitVec.add_assoc _ _ _)) heval
      · cases shift with
        | LSR | ASR | ROR =>
          dsimp only at heval; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
        | LSL =>
          dsimp only at heval
          split at heval
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨htn, rfl⟩
            cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
            | none => rw [hptr] at heval; nomatch heval
            | some p =>
              rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
              have hrn := relocAgrees_readReg64_concrete hag htn
              have hrm := relocAgrees_readReg64_asWholePtr hag hptr
              simp only [execAddSubShift, evalAddSub, shiftVal, shift64, Nat.zero_mod,
                BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm, Bool.false_eq_true, ↓reduceIte,
                addWithCarry64_add_val]
              exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (by
                rw [BitVec.add_comm (st.fs.readReg64 rn), BitVec.add_assoc, BitVec.add_comm off])) heval
          · split at heval
            · split at heval
              · split at heval <;> nomatch heval
              · nomatch heval
            · nomatch heval
    | SUB =>
      dsimp only at heval
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
      split at heval
      · rename_i htm_b; have hrm := relocAgrees_readReg64_concrete hag (beq_iff_eq.mp htm_b)
        cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hptr] at heval; nomatch heval
        | some p =>
          rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
          have hrn := relocAgrees_readReg64_asWholePtr hag hptr
          simp only [execAddSubShift, evalAddSub, CpuState.readReg, hrn, hrm, ↓reduceIte,
            addWithCarry64_sub_val]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (bv64_add_sub_assoc _ _ _)) heval
      · cases shift with
        | LSR | ASR | ROR =>
          dsimp only at heval; simp only [Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
        | LSL =>
          dsimp only at heval
          split at heval
          · rename_i ha; have hamt : amount = 0 := beq_iff_eq.mp ha; subst hamt
            cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
            | none => rw [hp1] at heval; nomatch heval
            | some p1 =>
              cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
              | none => rw [hp1, hp2] at heval; nomatch heval
              | some p2 =>
                rcases p1 with ⟨r1, o1⟩; rcases p2 with ⟨r2, o2⟩
                rw [hp1, hp2] at heval; dsimp only at heval
                split at heval
                · rename_i hreq; have hr12 : r1 = r2 := beq_iff_eq.mp hreq; subst hr12
                  have hrn := relocAgrees_readReg64_asWholePtr hag hp1
                  have hrm := relocAgrees_readReg64_asWholePtr hag hp2
                  simp only [execAddSubShift, evalAddSub, shiftVal, shift64, Nat.zero_mod,
                    BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm, ↓reduceIte,
                    addWithCarry64_sub_val]
                  exact writeGprChecked_sound hag (regTag_agrees_concrete_iff.mpr (by
                    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega)) heval
                · nomatch heval
          · nomatch heval
    | SUBS =>
      dsimp only at heval
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heval
      cases shift with
      | LSR | ASR | ROR =>
        dsimp only at heval; simp only [Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
      | LSL =>
        dsimp only at heval
        split at heval
        · rename_i ha; have hamt : amount = 0 := beq_iff_eq.mp ha; subst hamt
          cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hp1] at heval; nomatch heval
          | some p1 =>
            cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
            | none => rw [hp1, hp2] at heval; nomatch heval
            | some p2 =>
              rcases p1 with ⟨r1, o1⟩; rcases p2 with ⟨r2, o2⟩
              rw [hp1, hp2] at heval; dsimp only at heval
              split at heval
              · rename_i hreq; have hr12 : r1 = r2 := beq_iff_eq.mp hreq; subst hr12
                split at heval
                · rename_i hbnds; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnds
                  rcases hbnds with ⟨⟨hr1, ho1⟩, ho2⟩
                  have hrn := relocAgrees_readReg64_asWholePtr hag hp1
                  have hrm := relocAgrees_readReg64_asWholePtr hag hp2
                  have hb := hag.envValid.bounds r1 hr1; have he := hag.regionsValid.entries r1 hr1
                  have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
                  simp only [execAddSubShift, evalAddSub, shiftVal, shift64, Nat.zero_mod,
                    BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm, ↓reduceIte,
                    addWithCarry64_same_base_subs (by omega : (env r1).toNat < 2 ^ 48) ho1 ho2]
                  exact writeGprChecked_sound hag (regTag_agrees_concrete_iff.mpr rfl) heval
                · nomatch heval
              · nomatch heval
        · nomatch heval

/-! ## `addSubExt` & `dataProc3` -/

@[expose] def relocEvalAddSubExt (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat) (st : RelocState) : Option RelocState :=
  match w with
  | .W32 => none
  | .W64 =>
    let x := st.fs.readReg64 rn
    let y := st.fs.readReg64 rm
    if getGprTag st.rm rm == .concrete then
      match RegTag.asWholePtr st.rm.regions x (getGprTag st.rm rn) with
      | some (r, off) =>
        let rmv := extendVal .W64 y ext amount
        match op with
        | .ADD => writeGprChecked st .W64 rd (x + rmv) (.ptr r (off + rmv))
        | .SUB => writeGprChecked st .W64 rd (x - rmv) (.ptr r (off - rmv))
        | _ => none
      | none => none
    else none

theorem relocEvalAddSubExt_sound {w : Width} {op : AddSubOp} {rd rn rm : Reg}
    {ext : ExtendType} {amount : Nat} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalAddSubExt w op rd rn rm ext amount st = some st') :
    RelocAgrees st' env (execAddSubExt w op rd rn rm ext amount s) := by
  cases w with
  | W32 => nomatch heval
  | W64 =>
    unfold relocEvalAddSubExt at heval; dsimp only at heval
    split at heval
    · rename_i htm_b; have hrm := relocAgrees_readReg64_concrete hag (beq_iff_eq.mp htm_b)
      cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hptr] at heval; nomatch heval
      | some p =>
        rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
        have hrn := relocAgrees_readReg64_asWholePtr hag hptr
        cases op with
        | ADDS | SUBS => nomatch heval
        | ADD =>
          simp only [execAddSubExt, evalAddSub, CpuState.readReg, hrn, hrm, Bool.false_eq_true,
            ↓reduceIte, addWithCarry64_add_val]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (BitVec.add_assoc _ _ _)) heval
        | SUB =>
          simp only [execAddSubExt, evalAddSub, CpuState.readReg, hrn, hrm, ↓reduceIte,
            addWithCarry64_sub_val]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (bv64_add_sub_assoc _ _ _)) heval
    · nomatch heval

@[expose] def relocEvalDataProc3 (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg)
    (st : RelocState) : Option RelocState :=
  match w, op with
  | .W64, .MADD =>
    if getGprTag st.rm rn == .concrete && getGprTag st.rm rm == .concrete then
      match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 ra) (getGprTag st.rm ra) with
      | some (r, off) =>
        let prod := st.fs.readReg64 rn * st.fs.readReg64 rm
        writeGprChecked st .W64 rd (st.fs.readReg64 ra + prod) (.ptr r (off + prod))
      | none => none
    else none
  | _, _ => none

theorem relocEvalDataProc3_sound {w : Width} {op : DataProc3Op} {rd rn rm ra : Reg}
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalDataProc3 w op rd rn rm ra st = some st') :
    RelocAgrees st' env (execDataProc3 w op rd rn rm ra s) := by
  cases w with
  | W32 => nomatch heval
  | W64 =>
    cases op with
    | MADD =>
      unfold relocEvalDataProc3 at heval; dsimp only at heval
      split at heval
      · rename_i hcc; simp only [Bool.and_eq_true, beq_iff_eq] at hcc
        cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 ra) (getGprTag st.rm ra) with
        | none => rw [hptr] at heval; nomatch heval
        | some p =>
          rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
          have hrn := relocAgrees_readReg64_concrete hag hcc.1
          have hrm := relocAgrees_readReg64_concrete hag hcc.2
          have hra := relocAgrees_readReg64_asWholePtr hag hptr
          simp only [execDataProc3, hrn, hrm, hra]
          exact writeGprChecked_sound hag (regTag_agrees_ptr_iff.mpr (BitVec.add_assoc _ _ _)) heval
      · nomatch heval
    | _ => nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith
