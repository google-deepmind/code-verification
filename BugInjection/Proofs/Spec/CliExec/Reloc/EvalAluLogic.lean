/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith
import BugInjection.Proofs.Spec.CliExec.FastState
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore

/-!
# Tagged Logical ALU Evaluators (`Reloc.EvalAluLogic`)

Bytewise ORR/AND tag propagation (`orrShiftTag`, `andMaskTag`) and per-instruction tagged
evaluators + soundness theorems for `logicalShift` and `logicalImm`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic

public section

set_option autoImplicit false

open Arm64 (
  CpuState LogicalOp Reg ShiftType State Width evalLogical execLogicalImm execLogicalShift
  shift32 shift64 shiftVal
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  ByteTag RegTag RelocAgrees RelocState bv64Byte getGprTag regTag_agrees_concrete_iff
  regTag_agrees_ptr_iff regTag_ofBytes_getByte
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore (
  add_and_high_mask add_and_low12 add_and_low12_w32 add_or_low12 add_xor_low12 eor_ptrs_agrees
  relocAgrees_readReg64 relocAgrees_readReg64_asWholePtr relocAgrees_readReg64_concrete
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes (
  andByteTag andByteTag_agrees bv64Byte_and bv64Byte_or bv64Byte_shl_bytes bv64Byte_shl_bytes_w32
  bv64Byte_trunc32 orrByteTag orrByteTag_agrees
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith (
  trunc32_zeroExtend_trunc32 writeGprChecked writeGprChecked_sound
)

/-! ## Bytewise Tag Propagation Helpers -/

private def widthMask (w : Width) (v : BitVec 64) : BitVec 64 :=
  match w with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v

@[expose] def orrShiftTag (w : Width) (tn tm : RegTag) (x y : BitVec 64) (sh : Nat) :
    Option RegTag :=
  let nbytes := match w with | .W32 => 4 | .W64 => 8
  let byteAt (j : Nat) : Option ByteTag :=
    if j < nbytes then
      let bn := tn.getByte j
      let cn := bv64Byte x j
      let bm := if j < sh then .concrete else tm.getByte (j - sh)
      let cm := if j < sh then 0#8 else bv64Byte y (j - sh)
      orrByteTag bn bm cn cm
    else some .concrete
  match byteAt 0, byteAt 1, byteAt 2, byteAt 3, byteAt 4, byteAt 5, byteAt 6, byteAt 7 with
  | some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
    some (RegTag.ofBytes b0 b1 b2 b3 b4 b5 b6 b7)
  | _, _, _, _, _, _, _, _ => none

@[expose] def andMaskTag (w : Width) (tn : RegTag) (mask : BitVec 64) : Option RegTag :=
  let nbytes := match w with | .W32 => 4 | .W64 => 8
  let byteAt (j : Nat) : Option ByteTag :=
    if j < nbytes then andByteTag (tn.getByte j) (bv64Byte mask j) else some .concrete
  match byteAt 0, byteAt 1, byteAt 2, byteAt 3, byteAt 4, byteAt 5, byteAt 6, byteAt 7 with
  | some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
    some (RegTag.ofBytes b0 b1 b2 b3 b4 b5 b6 b7)
  | _, _, _, _, _, _, _, _ => none

private theorem orrShiftTag_agrees {env : Nat → BitVec 64} {w : Width} {tn tm t : RegTag}
    {cx rx cy ry : BitVec 64} {amount : Nat} (hamt : amount % 8 = 0)
    (hn : RegTag.Agrees env cx rx tn) (hm : RegTag.Agrees env cy ry tm)
    (ht : orrShiftTag w tn tm (widthMask w cx) (widthMask w cy)
            (match w with | .W32 => amount % 32 / 8 | .W64 => amount % 64 / 8) = some t) :
    RegTag.Agrees env
      (evalLogical w .ORR (widthMask w cx) (shiftVal w (widthMask w cy) .LSL amount) default).1
      (evalLogical w .ORR (widthMask w rx) (shiftVal w (widthMask w ry) .LSL amount) default).1 t := by
  cases w with
  | W64 =>
    unfold orrShiftTag at ht; dsimp only [widthMask] at ht ⊢
    split at ht
    · rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
      injection ht with ht; subst ht
      intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
      have hsh : amount % 64 = 8 * (amount % 64 / 8) := by omega
      dsimp only [evalLogical, shiftVal, shift64]
      rw [hsh, bv64Byte_or, bv64Byte_or, bv64Byte_shl_bytes _ hj, bv64Byte_shl_bytes _ hj]
      have hstep : ∀ (k : Nat) (hk : k < 8) (bk : ByteTag),
          (if k < 8 then
            orrByteTag (tn.getByte k)
              (if k < amount % 64 / 8 then .concrete else tm.getByte (k - amount % 64 / 8))
              (bv64Byte cx k)
              (if k < amount % 64 / 8 then 0#8 else bv64Byte cy (k - amount % 64 / 8))
           else some .concrete) = some bk →
          ByteTag.Agrees env
            (bv64Byte cx k ||| if k < amount % 64 / 8 then 0#8 else bv64Byte cy (k - amount % 64 / 8))
            (bv64Byte rx k ||| if k < amount % 64 / 8 then 0#8 else bv64Byte ry (k - amount % 64 / 8))
            bk := fun k hk bk hbk => by
        simp only [hk, ↓reduceIte] at hbk
        refine orrByteTag_agrees (hn k hk) ?_ hbk
        split
        · rfl
        · exact hm (k - amount % 64 / 8) (by omega)
      match j with
      | 0 => exact hstep 0 (by omega) b0 h0
      | 1 => exact hstep 1 (by omega) b1 h1
      | 2 => exact hstep 2 (by omega) b2 h2
      | 3 => exact hstep 3 (by omega) b3 h3
      | 4 => exact hstep 4 (by omega) b4 h4
      | 5 => exact hstep 5 (by omega) b5 h5
      | 6 => exact hstep 6 (by omega) b6 h6
      | 7 => exact hstep 7 (by omega) b7 h7
    · nomatch ht
  | W32 =>
    unfold orrShiftTag at ht; dsimp only [widthMask] at ht ⊢
    split at ht
    · rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
      injection ht with ht; subst ht
      intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
      have hsh : amount % 32 = 8 * (amount % 32 / 8) := by omega
      dsimp only [evalLogical, shiftVal, shift32]
      rw [trunc32_zeroExtend_trunc32, trunc32_zeroExtend_trunc32, hsh,
          bv64Byte_trunc32 _ hj, bv64Byte_trunc32 _ hj]
      have hstep : ∀ (k : Nat) (hk : k < 8) (bk : ByteTag),
          (if k < 4 then
            orrByteTag (tn.getByte k)
              (if k < amount % 32 / 8 then .concrete else tm.getByte (k - amount % 32 / 8))
              (bv64Byte ((cx.truncate 32).zeroExtend 64) k)
              (if k < amount % 32 / 8 then 0#8
               else bv64Byte ((cy.truncate 32).zeroExtend 64) (k - amount % 32 / 8))
           else some .concrete) = some bk →
          ByteTag.Agrees env
            (if k < 4 then bv64Byte ((cx.truncate 32).zeroExtend 64 |||
              ((cy.truncate 32 <<< (8 * (amount % 32 / 8))).zeroExtend 64)) k else 0#8)
            (if k < 4 then bv64Byte ((rx.truncate 32).zeroExtend 64 |||
              ((ry.truncate 32 <<< (8 * (amount % 32 / 8))).zeroExtend 64)) k else 0#8)
            bk := fun k hk bk hbk => by
        by_cases h4' : k < 4
        · simp only [h4', ↓reduceIte] at hbk ⊢
          rw [bv64Byte_or, bv64Byte_or, bv64Byte_trunc32 _ hk, bv64Byte_trunc32 _ hk,
              bv64Byte_shl_bytes_w32 _ hk, bv64Byte_shl_bytes_w32 _ hk]
          simp only [h4', ↓reduceIte]
          have hcn : bv64Byte ((cx.truncate 32).zeroExtend 64) k = bv64Byte cx k := by
            rw [bv64Byte_trunc32 _ hk]; simp [h4']
          rw [hcn] at hbk
          refine orrByteTag_agrees
            (bm := if k < amount % 32 / 8 then .concrete else tm.getByte (k - amount % 32 / 8))
            (hn k hk) ?_ ?_
          · split
            · rfl
            · exact hm (k - amount % 32 / 8) (by omega)
          · by_cases hlt : k < amount % 32 / 8
            · simpa [hlt] using hbk
            · have hk' : k - amount % 32 / 8 < 4 := by omega
              have hcm : bv64Byte ((cy.truncate 32).zeroExtend 64) (k - amount % 32 / 8) =
                  bv64Byte cy (k - amount % 32 / 8) := by
                rw [bv64Byte_trunc32 _ (by omega)]; simp [hk']
              simpa [hlt, hcm] using hbk
        · simp only [h4', ↓reduceIte, Option.some.injEq] at hbk ⊢
          subst hbk; rfl
      match j with
      | 0 => exact hstep 0 (by omega) b0 h0
      | 1 => exact hstep 1 (by omega) b1 h1
      | 2 => exact hstep 2 (by omega) b2 h2
      | 3 => exact hstep 3 (by omega) b3 h3
      | 4 => exact hstep 4 (by omega) b4 h4
      | 5 => exact hstep 5 (by omega) b5 h5
      | 6 => exact hstep 6 (by omega) b6 h6
      | 7 => exact hstep 7 (by omega) b7 h7
    · nomatch ht

private theorem andMaskTag_agrees {env : Nat → BitVec 64} {w : Width} {tn t : RegTag}
    {cx rx mask : BitVec 64} (hn : RegTag.Agrees env cx rx tn)
    (ht : andMaskTag w tn mask = some t) :
    RegTag.Agrees env (widthMask w (widthMask w cx &&& mask))
      (widthMask w (widthMask w rx &&& mask)) t := by
  cases w with
  | W64 =>
    unfold andMaskTag at ht; dsimp only [widthMask] at ht ⊢
    split at ht
    · rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
      injection ht with ht; subst ht
      intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj, bv64Byte_and, bv64Byte_and]
      have hstep : ∀ (k : Nat) (hk : k < 8) (bk : ByteTag),
          (if k < 8 then andByteTag (tn.getByte k) (bv64Byte mask k) else some .concrete) = some bk →
          ByteTag.Agrees env (bv64Byte cx k &&& bv64Byte mask k)
            (bv64Byte rx k &&& bv64Byte mask k) bk := fun k hk bk hbk => by
        simp only [hk, ↓reduceIte] at hbk
        exact andByteTag_agrees (hn k hk) hbk
      match j with
      | 0 => exact hstep 0 (by omega) b0 h0
      | 1 => exact hstep 1 (by omega) b1 h1
      | 2 => exact hstep 2 (by omega) b2 h2
      | 3 => exact hstep 3 (by omega) b3 h3
      | 4 => exact hstep 4 (by omega) b4 h4
      | 5 => exact hstep 5 (by omega) b5 h5
      | 6 => exact hstep 6 (by omega) b6 h6
      | 7 => exact hstep 7 (by omega) b7 h7
    · nomatch ht
  | W32 =>
    unfold andMaskTag at ht; dsimp only [widthMask] at ht ⊢
    split at ht
    · rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
      injection ht with ht; subst ht
      intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj,
        bv64Byte_trunc32 _ hj, bv64Byte_trunc32 _ hj]
      have hstep : ∀ (k : Nat) (hk : k < 8) (bk : ByteTag),
          (if k < 4 then andByteTag (tn.getByte k) (bv64Byte mask k) else some .concrete) = some bk →
          ByteTag.Agrees env
            (if k < 4 then bv64Byte ((cx.truncate 32).zeroExtend 64 &&& mask) k else 0#8)
            (if k < 4 then bv64Byte ((rx.truncate 32).zeroExtend 64 &&& mask) k else 0#8)
            bk := fun k hk bk hbk => by
        by_cases h4' : k < 4
        · simp only [h4', ↓reduceIte] at hbk ⊢
          rw [bv64Byte_and, bv64Byte_and, bv64Byte_trunc32 _ hk, bv64Byte_trunc32 _ hk]
          simp only [h4', ↓reduceIte]
          exact andByteTag_agrees (hn k hk) hbk
        · simp only [h4', ↓reduceIte, Option.some.injEq] at hbk ⊢
          subst hbk; rfl
      match j with
      | 0 => exact hstep 0 (by omega) b0 h0
      | 1 => exact hstep 1 (by omega) b1 h1
      | 2 => exact hstep 2 (by omega) b2 h2
      | 3 => exact hstep 3 (by omega) b3 h3
      | 4 => exact hstep 4 (by omega) b4 h4
      | 5 => exact hstep 5 (by omega) b5 h5
      | 6 => exact hstep 6 (by omega) b6 h6
      | 7 => exact hstep 7 (by omega) b7 h7
    · nomatch ht

/-! ## `logicalShift` -/

@[expose] def relocEvalLogicalShift (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) (st : RelocState) : Option RelocState :=
  let x := st.fs.readReg w rn
  let y := st.fs.readReg w rm
  let tn := getGprTag st.rm rn
  let tm := getGprTag st.rm rm
  match op, shift with
  | .ORR, .LSL =>
    if amount % 8 == 0 then
      let sh := match w with | .W32 => amount % 32 / 8 | .W64 => amount % 64 / 8
      match orrShiftTag w tn tm x y sh with
      | some t =>
        let (res, _) := evalLogical w .ORR x (shiftVal w y .LSL amount) st.fs.pstate
        writeGprChecked st w rd res t
      | none => none
    else none
  | .AND, .LSL =>
    match w with
    | .W64 =>
      if amount == 0 && tm == .concrete then
        match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) tn with
        | some (r, off) =>
          if r < st.rm.regions.length then
            if (st.fs.readReg64 rm).toNat ≤ 0xfff then
              writeGprChecked st .W64 rd (off &&& st.fs.readReg64 rm) .concrete
            else if (~~~st.fs.readReg64 rm).toNat ≤ 0xfff then
              writeGprChecked st .W64 rd (st.fs.readReg64 rn &&& st.fs.readReg64 rm)
                (.ptr r (off &&& st.fs.readReg64 rm))
            else none
          else none
        | none => none
      else none
    | .W32 => none
  | .ANDS, .LSL =>
    match w with
    | .W64 =>
      if amount == 0 && tm == .concrete then
        match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) tn with
        | some (r, off) =>
          if r < st.rm.regions.length && (st.fs.readReg64 rm).toNat ≤ 0xfff then
            let (res, optPs) := evalLogical .W64 .ANDS off (st.fs.readReg64 rm) st.fs.pstate
            writeGprChecked st .W64 rd res .concrete optPs
          else none
        | none => none
      else none
    | .W32 => none
  | .EOR, .LSL =>
    match w with
    | .W64 =>
      if amount == 0 then
        match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) tn,
              RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) tm with
        | some (r1, o1), some (r2, o2) =>
          if r1 < st.rm.regions.length && r2 < st.rm.regions.length then
            let t : RegTag := .bytes .concrete (.masked 0x0f#8) (.masked 0#8) (.masked 0#8)
                                     (.masked 0#8) (.masked 0#8) (.masked 0#8) (.masked 0#8)
            writeGprChecked st .W64 rd (o1 ^^^ o2) t
          else none
        | _, _ => none
      else none
    | .W32 => none
  | _, _ => none

theorem relocEvalLogicalShift_sound {w : Width} {op : LogicalOp} {rd rn rm : Reg}
    {shift : ShiftType} {amount : Nat} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalLogicalShift w op rd rn rm shift amount st = some st') :
    RelocAgrees st' env (execLogicalShift w op rd rn rm shift amount s) := by
  unfold relocEvalLogicalShift at heval; dsimp only at heval
  cases shift with
  | LSR | ASR | ROR => cases op <;> nomatch heval
  | LSL =>
    cases op with
    | BIC | ORN | EON | BICS => nomatch heval
    | ORR =>
      dsimp only at heval
      split at heval
      · rename_i hamt_b; have hamt : amount % 8 = 0 := beq_iff_eq.mp hamt_b
        cases w with
        | W64 =>
          dsimp only at heval
          cases ht : orrShiftTag .W64 (getGprTag st.rm rn) (getGprTag st.rm rm)
              (st.fs.readReg .W64 rn) (st.fs.readReg .W64 rm) (amount % 64 / 8) with
          | none => rw [ht] at heval; nomatch heval
          | some t =>
            rw [ht] at heval; dsimp only at heval
            have ho := orrShiftTag_agrees (w := .W64) hamt (relocAgrees_readReg64 hag rn)
              (relocAgrees_readReg64 hag rm) (by simpa [widthMask, FastState.readReg] using ht)
            dsimp only [widthMask, evalLogical] at ho
            simp only [execLogicalShift, evalLogical, CpuState.readReg]
            exact writeGprChecked_sound (w := .W64) hag ho heval
        | W32 =>
          dsimp only at heval
          cases ht : orrShiftTag .W32 (getGprTag st.rm rn) (getGprTag st.rm rm)
              (st.fs.readReg .W32 rn) (st.fs.readReg .W32 rm) (amount % 32 / 8) with
          | none => rw [ht] at heval; nomatch heval
          | some t =>
            rw [ht] at heval; dsimp only at heval
            have ho := orrShiftTag_agrees (w := .W32) hamt (relocAgrees_readReg64 hag rn)
              (relocAgrees_readReg64 hag rm)
              (by simpa [widthMask, FastState.readReg, FastState.readReg32] using ht)
            dsimp only [widthMask, evalLogical] at ho
            simp only [execLogicalShift, evalLogical, CpuState.readReg, CpuState.readReg32]
            exact writeGprChecked_sound (w := .W32) hag
              (by simpa [trunc32_zeroExtend_trunc32, FastState.readReg, FastState.readReg32, evalLogical] using ho) heval
      · nomatch heval
    | AND =>
      cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval
        split at heval
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, htm⟩
          cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hptr] at heval; nomatch heval
          | some p =>
            rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
            split at heval
            · rename_i hr
              have hrn := relocAgrees_readReg64_asWholePtr hag hptr
              have hrm := relocAgrees_readReg64_concrete hag htm
              have hmod : (env r).toNat % 4096 = 0 := (hag.envValid.bounds r hr).2.1
              split at heval
              · rename_i hle
                simp only [execLogicalShift, evalLogical, shiftVal, shift64, Nat.zero_mod,
                  BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm, add_and_low12 (b := off) hmod hle]
                exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_concrete_iff.mpr rfl) heval
              · split at heval
                · rename_i hnot
                  simp only [execLogicalShift, evalLogical, shiftVal, shift64, Nat.zero_mod,
                    BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm,
                    add_and_high_mask (b := off) hmod hnot]
                  exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_ptr_iff.mpr rfl) heval
                · nomatch heval
            · nomatch heval
        · nomatch heval
    | ANDS =>
      cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval
        split at heval
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, htm⟩
          cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hptr] at heval; nomatch heval
          | some p =>
            rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
            split at heval
            · rename_i hbnds; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnds
              have hrn := relocAgrees_readReg64_asWholePtr hag hptr
              have hrm := relocAgrees_readReg64_concrete hag htm
              have hmod : (env r).toNat % 4096 = 0 := (hag.envValid.bounds r hbnds.1).2.1
              simp only [execLogicalShift, evalLogical, shiftVal, shift64, Nat.zero_mod,
                BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm, add_and_low12 (b := off) hmod hbnds.2]
              exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_concrete_iff.mpr rfl) heval
            · nomatch heval
        · nomatch heval
    | EOR =>
      cases w with
      | W32 => nomatch heval
      | W64 =>
        dsimp only at heval
        split at heval
        · rename_i hamt_b; have hamt : amount = 0 := beq_iff_eq.mp hamt_b; subst hamt
          cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
          | none => rw [hp1] at heval; nomatch heval
          | some p1 =>
            cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
            | none => rw [hp1, hp2] at heval; nomatch heval
            | some p2 =>
              rcases p1 with ⟨r1, o1⟩; rcases p2 with ⟨r2, o2⟩
              rw [hp1, hp2] at heval; dsimp only at heval
              split at heval
              · rename_i hr12; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr12
                have hrn := relocAgrees_readReg64_asWholePtr hag hp1
                have hrm := relocAgrees_readReg64_asWholePtr hag hp2
                have hm1 : (env r1).toNat % 4096 = 0 := (hag.envValid.bounds r1 hr12.1).2.1
                have hm2 : (env r2).toNat % 4096 = 0 := (hag.envValid.bounds r2 hr12.2).2.1
                simp only [execLogicalShift, evalLogical, shiftVal, shift64, Nat.zero_mod,
                  BitVec.shiftLeft_zero, CpuState.readReg, hrn, hrm]
                exact writeGprChecked_sound (w := .W64) hag (eor_ptrs_agrees hm1 hm2) heval
              · nomatch heval
        · nomatch heval

/-! ## `logicalImm` -/

@[expose] def relocEvalLogicalImm (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) (st : RelocState) : Option RelocState :=
  let x64 := st.fs.readReg64 rn
  let x := st.fs.readReg w rn
  let tn := getGprTag st.rm rn
  let tryPtr : Option RelocState :=
    match RegTag.asWholePtr st.rm.regions x64 tn with
    | some (r, off) =>
      if r < st.rm.regions.length then
        match op, w with
        | .AND, .W64 =>
          if mask.toNat ≤ 0xfff then writeGprChecked st .W64 rd (off &&& mask) .concrete
          else if (~~~mask).toNat ≤ 0xfff then
            writeGprChecked st .W64 rd (x64 &&& mask) (.ptr r (off &&& mask))
          else none
        | .AND, .W32 =>
          if mask.toNat ≤ 0xfff then
            let (res, optPs) := evalLogical .W32 .AND off mask st.fs.pstate
            writeGprChecked st .W32 rd res .concrete optPs
          else none
        | .ANDS, _ =>
          if mask.toNat ≤ 0xfff then
            let (res, optPs) := evalLogical w .ANDS off mask st.fs.pstate
            writeGprChecked st w rd res .concrete optPs
          else none
        | .ORR, .W64 =>
          if mask.toNat ≤ 0xfff then writeGprChecked st .W64 rd (x64 ||| mask) (.ptr r (off ||| mask))
          else none
        | .EOR, .W64 =>
          if mask.toNat ≤ 0xfff then writeGprChecked st .W64 rd (x64 ^^^ mask) (.ptr r (off ^^^ mask))
          else none
        | _, _ => none
      else none
    | none => none
  match tryPtr with
  | some st' => some st'
  | none =>
    match op with
    | .AND =>
      match andMaskTag w tn mask with
      | some t =>
        let (res, optPs) := evalLogical w .AND x mask st.fs.pstate
        writeGprChecked st w rd res t optPs
      | none => none
    | .ANDS =>
      match andMaskTag w tn mask with
      | some .concrete =>
        let (res, optPs) := evalLogical w .ANDS x mask st.fs.pstate
        writeGprChecked st w rd res .concrete optPs
      | _ => none
    | _ => none

theorem relocEvalLogicalImm_sound {w : Width} {op : LogicalOp} {rd rn : Reg}
    {mask : BitVec 64} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalLogicalImm w op rd rn mask st = some st') :
    RelocAgrees st' env (execLogicalImm w op rd rn mask s) := by
  unfold relocEvalLogicalImm at heval; dsimp only at heval
  split at heval
  · rename_i st0 htry; injection heval with hst; subst hst
    cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
    | none => rw [hptr] at htry; nomatch htry
    | some p =>
      rcases p with ⟨r, off⟩; rw [hptr] at htry; dsimp only at htry
      split at htry
      · rename_i hr
        have hrn := relocAgrees_readReg64_asWholePtr hag hptr
        have hmod : (env r).toNat % 4096 = 0 := (hag.envValid.bounds r hr).2.1
        cases op <;> cases w <;> dsimp only at htry
        all_goals first
          | contradiction
          | (split at htry
             · rename_i hle
               first
                 | (simp only [execLogicalImm, evalLogical, CpuState.readReg, hrn,
                      add_and_low12 (b := off) hmod hle]
                    exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_concrete_iff.mpr rfl) htry)
                 | (simp only [execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg32, hrn,
                      add_and_low12_w32 (b := off) hmod hle]
                    exact writeGprChecked_sound (w := .W32) hag (regTag_agrees_concrete_iff.mpr rfl) htry)
                 | (simp only [execLogicalImm, evalLogical, CpuState.readReg, hrn,
                      add_or_low12 (b := off) hmod hle]
                    exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_ptr_iff.mpr rfl) htry)
                 | (simp only [execLogicalImm, evalLogical, CpuState.readReg, hrn,
                      add_xor_low12 (b := off) hmod hle]
                    exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_ptr_iff.mpr rfl) htry)
             · first
                 | contradiction
                 | (split at htry
                    · rename_i hnot
                      simp only [execLogicalImm, evalLogical, CpuState.readReg, hrn,
                        add_and_high_mask (b := off) hmod hnot]
                      exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_ptr_iff.mpr rfl) htry
                    · contradiction))
      · nomatch htry
  · cases op with
    | BIC | ORR | ORN | EOR | EON | BICS => nomatch heval
    | AND =>
      dsimp only at heval
      cases ht : andMaskTag w (getGprTag st.rm rn) mask with
      | none => rw [ht] at heval; nomatch heval
      | some t =>
        rw [ht] at heval; dsimp only at heval
        have hag_and := andMaskTag_agrees (relocAgrees_readReg64 hag rn) ht
        cases w with
        | W64 =>
          dsimp only [widthMask] at hag_and
          simp only [execLogicalImm, evalLogical, CpuState.readReg]
          exact writeGprChecked_sound (w := .W64) hag hag_and heval
        | W32 =>
          dsimp only [widthMask] at hag_and
          simp only [execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg32]
          exact writeGprChecked_sound (w := .W32) hag
            (by simpa [trunc32_zeroExtend_trunc32, FastState.readReg, FastState.readReg32, evalLogical] using hag_and) heval
    | ANDS =>
      dsimp only at heval
      cases ht : andMaskTag w (getGprTag st.rm rn) mask with
      | none => rw [ht] at heval; nomatch heval
      | some t =>
        rw [ht] at heval
        cases t with
        | ptr _ _ | bytes _ _ _ _ _ _ _ _ => nomatch heval
        | concrete =>
          dsimp only at heval
          have heq := regTag_agrees_concrete_iff.mp (andMaskTag_agrees (relocAgrees_readReg64 hag rn) ht)
          cases w with
          | W64 =>
            dsimp only [widthMask] at heq
            simp only [execLogicalImm, evalLogical, CpuState.readReg, heq]
            exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_concrete_iff.mpr rfl) heval
          | W32 =>
            dsimp only [widthMask] at heq
            have h32eq : ((s.readReg32 rn).zeroExtend 64 &&& mask).truncate 32 =
                ((st.fs.readReg32 rn).zeroExtend 64 &&& mask).truncate 32 := by
              have h := congrArg (BitVec.truncate 32) heq
              simpa [trunc32_zeroExtend_trunc32, CpuState.readReg32, FastState.readReg32] using h
            simp only [execLogicalImm, evalLogical, CpuState.readReg, h32eq]
            exact writeGprChecked_sound (w := .W32) hag (regTag_agrees_concrete_iff.mpr rfl) heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluLogic
