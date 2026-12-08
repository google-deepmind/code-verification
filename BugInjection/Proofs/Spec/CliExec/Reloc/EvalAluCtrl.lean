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
# Tagged Bitfield, Conditional & Branch Evaluators (`Reloc.EvalAluCtrl`)

Per-instruction tagged evaluators and soundness theorems for `bitfield`, `condSelect`,
`condCompareImm`, `condCompareReg`, `cbz`, and `tbz`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl

public section

set_option autoImplicit false

open Arm64 (
  BitfieldOp CondCode CondSelectOp ConditionHolds CpuState PState Reg State Width evalAddSub
  evalBitfield execBitfield execCondCompare execCondSelect execInstPure
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  ByteTag RegTag RelocAgrees RelocState bv64Byte getGprTag
  regTag_agrees_concrete_iff regTag_agrees_ptr_iff regTag_ofBytes_getByte
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore (
  addWithCarry64_ptr_adds addWithCarry64_ptr_subs addWithCarry64_same_base_subs add_getLsbD_lt_12
  env_ptr_toNat_bounds ptr_ne_zero_of_bounds relocAgrees_advancePC
  relocAgrees_readReg64 relocAgrees_readReg64_asWholePtr relocAgrees_readReg64_concrete
  relocAgrees_setPC relocAgrees_setPState
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes (
  bfxilByte0Tag bfxilByte0Tag_agrees bv64Byte_bfi64 bv64Byte_bfxil32 bv64Byte_shl_bytes
  bv64Byte_ushr_bytes bv64Byte_ushr_bytes_w32 tbz_bit_eq_of_byteTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluArith (
  applyOptPStateFs trunc32_zeroExtend_trunc32 writeGprChecked writeGprChecked_sound
)

/-! ## `bitfield` -/

@[expose] def relocEvalBitfield (w : Width) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (st : RelocState) : Option RelocState :=
  let N := match w with | .W32 => 32 | .W64 => 64
  let ir := immr % N
  let is_ := imms % N
  let dst := st.fs.readReg w rd
  let src := st.fs.readReg w rn
  let td := getGprTag st.rm rd
  let tn := getGprTag st.rm rn
  let res := evalBitfield w op dst src immr imms
  match op, w with
  | .UBFM, .W64 =>
    if is_ == 63 && ir % 8 == 0 then
      let sh := ir / 8
      let b (j : Nat) := if j + sh < 8 then tn.getByte (j + sh) else .concrete
      writeGprChecked st .W64 rd res (RegTag.ofBytes (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))
    else if ir > is_ && (64 - ir) % 8 == 0 && is_ + 1 == ir then
      let sh := (64 - ir) / 8
      let b (j : Nat) := if j < sh then .concrete else tn.getByte (j - sh)
      writeGprChecked st .W64 rd res (RegTag.ofBytes (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))
    else if ir ≤ is_ && is_ < 8 then
      match tn.getByte 0 with
      | .concrete =>
        writeGprChecked st .W64 rd res .concrete
      | .ptrByte r off lane =>
        if lane.val == 0 && decide (r < st.rm.regions.length) then
          writeGprChecked st .W64 rd (evalBitfield .W64 .UBFM dst off immr imms) .concrete
        else none
      | .masked m =>
        let lowMask8 : BitVec 8 := BitVec.ofNat 8 (Nat.shiftLeft 1 (is_ - ir + 1) - 1)
        let m' : BitVec 8 := (m >>> ir) ||| ~~~lowMask8
        let outTag : RegTag :=
          if m' == 0xff#8 then .concrete
          else .bytes (.masked m') .concrete .concrete .concrete .concrete .concrete .concrete .concrete
        writeGprChecked st .W64 rd res outTag
    else if ir ≤ is_ && is_ < 12 then
      match tn.asWholePtr st.rm.regions src with
      | some (r, off) =>
        if decide (r < st.rm.regions.length) then
          writeGprChecked st .W64 rd (evalBitfield .W64 .UBFM dst off immr imms) .concrete
        else none
      | none => none
    else none
  | .UBFM, .W32 =>
    if is_ == 31 && ir % 8 == 0 then
      let sh := ir / 8
      let b (j : Nat) := if j + sh < 4 then tn.getByte (j + sh) else .concrete
      writeGprChecked st .W32 rd res
        (RegTag.ofBytes (b 0) (b 1) (b 2) (b 3) .concrete .concrete .concrete .concrete)
    else none
  | .BFM, .W64 =>
    if ir > is_ && (64 - ir) % 8 == 0 && (is_ + 1) % 8 == 0 then
      let posB := (64 - ir) / 8
      let lenB := (is_ + 1) / 8
      let b (j : Nat) := if posB ≤ j && j < posB + lenB then tn.getByte (j - posB) else td.getByte j
      writeGprChecked st .W64 rd res (RegTag.ofBytes (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))
    else none
  | .BFM, .W32 =>
    if ir == 0 && is_ < 8 && tn == .concrete then
      let lowMask8 : BitVec 8 := BitVec.ofNat 8 (Nat.shiftLeft 1 (is_ + 1) - 1)
      let b0 := bfxilByte0Tag (td.getByte 0) lowMask8
      writeGprChecked st .W32 rd res
        (RegTag.ofBytes b0 (td.getByte 1) (td.getByte 2) (td.getByte 3)
                        .concrete .concrete .concrete .concrete)
    else none
  | _, _ => none

theorem relocEvalBitfield_sound {w : Width} {op : BitfieldOp} {rd rn : Reg}
    {immr imms : Nat} {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalBitfield w op rd rn immr imms st = some st') :
    RelocAgrees st' env (execBitfield w op rd rn immr imms s) := by
  unfold relocEvalBitfield at heval; dsimp only at heval
  have htd := relocAgrees_readReg64 hag rd
  have htn := relocAgrees_readReg64 hag rn
  cases op with
  | SBFM => cases w <;> nomatch heval
  | UBFM =>
    cases w with
    | W64 =>
      dsimp only at heval
      split at heval
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨his, hir⟩
        have hsh : immr % 64 = 8 * (immr % 64 / 8) := by omega
        have h1 : ∀ d v : BitVec 64, evalBitfield .W64 .UBFM d v immr imms = v >>> (8 * (immr % 64 / 8)) := by
          intro d v
          simp only [evalBitfield, his, ← hsh, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
            Bool.true_and, ↓reduceIte, beq_self_eq_true]
        simp only [execBitfield]; refine writeGprChecked_sound (w := .W64) hag ?_ heval
        intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
        simp only [CpuState.readReg, FastState.readReg, h1, bv64Byte_ushr_bytes _ hj]
        have hstep : ∀ k : Nat, ByteTag.Agrees env
            (if k + immr % 64 / 8 < 8 then bv64Byte (st.fs.readReg64 rn) (k + immr % 64 / 8) else 0#8)
            (if k + immr % 64 / 8 < 8 then bv64Byte (s.readReg64 rn) (k + immr % 64 / 8) else 0#8)
            (if k + immr % 64 / 8 < 8 then (getGprTag st.rm rn).getByte (k + immr % 64 / 8) else .concrete) := by
          intro k
          split
          · rename_i hlt; exact htn _ hlt
          · rfl
        match j with
        | 0 => exact hstep 0 | 1 => exact hstep 1 | 2 => exact hstep 2 | 3 => exact hstep 3
        | 4 => exact hstep 4 | 5 => exact hstep 5 | 6 => exact hstep 6 | 7 => exact hstep 7
      · split at heval
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨hgt, hdiv⟩, hsucc⟩
          have hsh : 64 - immr % 64 = 8 * ((64 - immr % 64) / 8) := by omega
          have hne64 : (immr % 64 == 64) = false := beq_false_of_ne (by omega)
          have h1 : ∀ d v : BitVec 64, evalBitfield .W64 .UBFM d v immr imms = v <<< (8 * ((64 - immr % 64) / 8)) := by
            intro d v
            simp only [evalBitfield, hsucc, hgt, hne64, ← hsh,
              show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
              show (BitfieldOp.UBFM == BitfieldOp.SBFM) = false by decide,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, decide_true]
          simp only [execBitfield]; refine writeGprChecked_sound (w := .W64) hag ?_ heval
          intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
          simp only [CpuState.readReg, FastState.readReg, h1, bv64Byte_shl_bytes _ hj]
          have hstep : ∀ (k : Nat) (_ : k < 8), ByteTag.Agrees env
              (if k < (64 - immr % 64) / 8 then 0#8 else bv64Byte (st.fs.readReg64 rn) (k - (64 - immr % 64) / 8))
              (if k < (64 - immr % 64) / 8 then 0#8 else bv64Byte (s.readReg64 rn) (k - (64 - immr % 64) / 8))
              (if k < (64 - immr % 64) / 8 then .concrete else (getGprTag st.rm rn).getByte (k - (64 - immr % 64) / 8)) := by
            intro k hk
            split
            · rfl
            · exact htn _ (by omega)
          match j with
          | 0 => exact hstep 0 (by omega) | 1 => exact hstep 1 (by omega)
          | 2 => exact hstep 2 (by omega) | 3 => exact hstep 3 (by omega)
          | 4 => exact hstep 4 (by omega) | 5 => exact hstep 5 (by omega)
          | 6 => exact hstep 6 (by omega) | 7 => exact hstep 7 (by omega)
        · split at heval
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨hle, hlt8⟩
            have hne64 : (imms % 64 + 1 == 64) = false := beq_false_of_ne (by omega)
            have hngt : ¬ (immr % 64 > imms % 64) := by omega
            have hlen_le8 : imms % 64 - immr % 64 + 1 ≤ 8 := by omega
            have heval_eq : ∀ d v : BitVec 64,
                evalBitfield .W64 .UBFM d v immr imms =
                  (v >>> (immr % 64)) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1) := by
              intro d v
              simp only [evalBitfield, hne64, hngt, hle,
                show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
                show (BitfieldOp.UBFM == BitfieldOp.SBFM) = false by decide,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_false]
            have hmask64_bit : ∀ k : Nat, k < 64 →
                (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)).getLsbD k =
                  decide (k < imms % 64 - immr % 64 + 1) := by
              intro k hk
              rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
              have hpow : Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) = 2 ^ (imms % 64 - immr % 64 + 1) := by
                change 1 <<< _ = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
              rw [hpow]
              have hlt64 : 2 ^ (imms % 64 - immr % 64 + 1) - 1 < 2 ^ 64 := by
                have hle' : 2 ^ (imms % 64 - immr % 64 + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
                have hpos : 0 < 2 ^ (imms % 64 - immr % 64 + 1) := Nat.pow_pos (by omega)
                omega
              rw [Nat.mod_eq_of_lt hlt64, Nat.testBit_two_pow_sub_one]
            have hbyte0 : ∀ d v : BitVec 64, ∀ i < 8,
                (bv64Byte (evalBitfield .W64 .UBFM d v immr imms) 0).getLsbD i =
                  if i < imms % 64 - immr % 64 + 1 then (bv64Byte v 0).getLsbD (immr % 64 + i) else false := by
              intro d v i hi
              rw [heval_eq]
              simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                BitVec.getLsbD_and, Nat.mul_zero, Nat.zero_add, hi, decide_true, Bool.true_and,
                hmask64_bit i (by omega)]
              by_cases hlt : i < imms % 64 - immr % 64 + 1
              · simp [hlt, show immr % 64 + i < 8 by omega]
              · simp [hlt]
            have hbyte_hi : ∀ d v : BitVec 64, ∀ j : Nat, 1 ≤ j → j < 8 →
                bv64Byte (evalBitfield .W64 .UBFM d v immr imms) j = 0#8 := by
              intro d v j hj1 hj8
              rw [heval_eq]
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                BitVec.getLsbD_and, BitVec.getLsbD_zero, hi, decide_true,
                hmask64_bit (8 * j + i) (by omega), show ¬(8 * j + i < imms % 64 - immr % 64 + 1) by omega,
                decide_false, Bool.and_false]
            have hb0 := htn 0 (by decide)
            cases htag0 : (getGprTag st.rm rn).getByte 0 with
            | concrete =>
              rw [htag0] at heval hb0
              have hb0' : bv64Byte (s.readReg64 rn) 0 = bv64Byte (st.fs.readReg64 rn) 0 := hb0
              simp only [execBitfield]; refine writeGprChecked_sound (w := .W64) hag ?_ heval
              intro j hj
              change bv64Byte (evalBitfield .W64 .UBFM (s.readReg .W64 rd) (s.readReg .W64 rn) immr imms) j =
                bv64Byte (evalBitfield .W64 .UBFM (st.fs.readReg .W64 rd) (st.fs.readReg .W64 rn) immr imms) j
              by_cases hj0 : j = 0
              · subst hj0
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                rw [hbyte0, hbyte0]; simp only [CpuState.readReg, FastState.readReg, hb0']
                all_goals exact hi
              · rw [hbyte_hi _ _ j (by omega) hj, hbyte_hi _ _ j (by omega) hj]
            | ptrByte r off lane =>
              rw [htag0] at heval hb0; dsimp only at heval
              split at heval
              · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                rcases hcond with ⟨hlane0, hr⟩
                have hmod : (env r).toNat % 4096 = 0 := (hag.envValid.bounds r hr).2.1
                have hb0' : bv64Byte (s.readReg64 rn) 0 = bv64Byte off 0 := by
                  have h1 : bv64Byte (s.readReg64 rn) 0 = bv64Byte (env r + off) 0 := by
                    dsimp only [ByteTag.Agrees] at hb0
                    rw [hlane0] at hb0
                    exact hb0
                  rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                  simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                    Nat.mul_zero, Nat.zero_add, hi, decide_true, Bool.true_and]
                  exact add_getLsbD_lt_12 hmod (by omega)
                simp only [execBitfield]; refine writeGprChecked_sound (w := .W64) hag ?_ heval
                intro j hj
                change bv64Byte (evalBitfield .W64 .UBFM (s.readReg .W64 rd) (s.readReg .W64 rn) immr imms) j =
                  bv64Byte (evalBitfield .W64 .UBFM (st.fs.readReg .W64 rd) off immr imms) j
                by_cases hj0 : j = 0
                · subst hj0
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  rw [hbyte0, hbyte0]; simp only [CpuState.readReg, hb0']
                  all_goals exact hi
                · rw [hbyte_hi _ _ j (by omega) hj, hbyte_hi _ _ j (by omega) hj]
              · nomatch heval
            | masked m =>
              rw [htag0] at heval hb0; dsimp only at heval
              have hmask8_bit : ∀ k < 8,
                  (BitVec.ofNat 8 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)).getLsbD k =
                    decide (k < imms % 64 - immr % 64 + 1) := by
                intro k hk
                rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
                have hpow : Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) = 2 ^ (imms % 64 - immr % 64 + 1) := by
                  change 1 <<< _ = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
                rw [hpow]
                have hlt8' : 2 ^ (imms % 64 - immr % 64 + 1) - 1 < 2 ^ 8 := by
                  have hle' : 2 ^ (imms % 64 - immr % 64 + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
                  have hpos : 0 < 2 ^ (imms % 64 - immr % 64 + 1) := Nat.pow_pos (by omega)
                  omega
                rw [Nat.mod_eq_of_lt hlt8', Nat.testBit_two_pow_sub_one]
              have hm_eq :
                  bv64Byte (evalBitfield .W64 .UBFM (s.readReg .W64 rd) (s.readReg .W64 rn) immr imms) 0 &&&
                    ((m >>> (immr % 64)) ||| ~~~BitVec.ofNat 8 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)) =
                  bv64Byte (evalBitfield .W64 .UBFM (st.fs.readReg .W64 rd) (st.fs.readReg .W64 rn) immr imms) 0 &&&
                    ((m >>> (immr % 64)) ||| ~~~BitVec.ofNat 8 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)) := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
                  BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
                  hbyte0 _ _ i hi, hmask8_bit i hi]
                by_cases hlt : i < imms % 64 - immr % 64 + 1
                · simp only [hlt, ↓reduceIte, decide_true, Bool.not_true, Bool.or_false]
                  have hmi := congrArg (fun x : BitVec 8 => x.getLsbD (immr % 64 + i)) hb0
                  simp only [BitVec.getLsbD_and] at hmi
                  simpa [CpuState.readReg, FastState.readReg] using hmi
                · simp [hlt]
              simp only [execBitfield]; refine writeGprChecked_sound (w := .W64) hag ?_ heval
              intro j hj; dsimp only
              by_cases hff : ((m >>> (immr % 64)) ||| ~~~BitVec.ofNat 8 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1) == 0xff#8) = true
              · simp only [hff, ↓reduceIte, RegTag.getByte]
                by_cases hj0 : j = 0
                · subst hj0
                  have hff' : (m >>> (immr % 64)) ||| ~~~BitVec.ofNat 8 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1) = 0xff#8 :=
                    beq_iff_eq.mp hff
                  rw [hff'] at hm_eq
                  change bv64Byte _ 0 = bv64Byte _ 0
                  have hff_and : ∀ x : BitVec 8, x &&& 0xff#8 = x := fun x => by
                    change x &&& BitVec.allOnes 8 = x; exact BitVec.and_allOnes
                  rw [hff_and, hff_and] at hm_eq
                  exact hm_eq
                · have hgt0 : 1 ≤ j := by omega
                  change bv64Byte _ j = bv64Byte _ j
                  rw [hbyte_hi _ _ j hgt0 hj, hbyte_hi _ _ j hgt0 hj]
              · simp only [hff]
                match j with
                | 0 => exact hm_eq
                | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
                  change bv64Byte _ _ = bv64Byte _ _
                  rw [hbyte_hi _ _ _ (by omega) hj, hbyte_hi _ _ _ (by omega) hj]
          · split at heval
            · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              rcases hc with ⟨hle, hlt12⟩
              cases hptr : (getGprTag st.rm rn).asWholePtr st.rm.regions (st.fs.readReg .W64 rn) with
              | none => rw [hptr] at heval; nomatch heval
              | some p =>
                rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
                split at heval
                · rename_i hr_dec
                  have hr : r < st.rm.regions.length := of_decide_eq_true hr_dec
                  have hrn : s.readReg64 rn = env r + off := relocAgrees_readReg64_asWholePtr hag hptr
                  have hmod : (env r).toNat % 4096 = 0 := (hag.envValid.bounds r hr).2.1
                  have hne64 : (imms % 64 + 1 == 64) = false := beq_false_of_ne (by omega)
                  have hngt : ¬ (immr % 64 > imms % 64) := by omega
                  have heq : evalBitfield .W64 .UBFM (s.readReg .W64 rd) (s.readReg .W64 rn) immr imms =
                      evalBitfield .W64 .UBFM (st.fs.readReg .W64 rd) off immr imms := by
                    simp only [CpuState.readReg, hrn, evalBitfield, hne64, hngt, hle,
                      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
                      show (BitfieldOp.UBFM == BitfieldOp.SBFM) = false by decide,
                      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_false]
                    apply BitVec.eq_of_getLsbD_eq; intro i hi
                    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
                    by_cases hlen : i < imms % 64 - immr % 64 + 1
                    · rw [add_getLsbD_lt_12 hmod (by omega)]
                    · have hmask : (BitVec.ofNat 64 (2 ^ (imms % 64 - immr % 64 + 1) - 1)).getLsbD i = false := by
                        rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
                        have hlt2 : 2 ^ (imms % 64 - immr % 64 + 1) - 1 < 2 ^ i := by
                          have hpow : 2 ^ (imms % 64 - immr % 64 + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
                          have hpos : 0 < 2 ^ (imms % 64 - immr % 64 + 1) := Nat.pow_pos (by omega)
                          omega
                        exact Nat.testBit_lt_two_pow hlt2
                      simp [Nat.shiftLeft_eq, hmask]
                  simp only [execBitfield, heq]
                  exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_concrete_iff.mpr rfl) heval
                · nomatch heval
            · nomatch heval
    | W32 =>
      dsimp only at heval
      split at heval
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨his, hir⟩
        have hsh : immr % 32 = 8 * (immr % 32 / 8) := by omega
        have h1 : ∀ d v : BitVec 64,
            ((evalBitfield .W32 .UBFM d ((v.truncate 32).zeroExtend 64) immr imms).truncate 32).zeroExtend 64 =
            (((v.truncate 32).zeroExtend 64 >>> (8 * (immr % 32 / 8))).truncate 32).zeroExtend 64 := by
          intro d v
          simp only [evalBitfield, his, ← hsh,
            show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
            Bool.true_and, ↓reduceIte, beq_self_eq_true, trunc32_zeroExtend_trunc32]
        simp only [execBitfield]; refine writeGprChecked_sound (w := .W32) hag ?_ heval
        intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
        simp only [CpuState.readReg, CpuState.readReg32, FastState.readReg, FastState.readReg32,
          h1, bv64Byte_ushr_bytes_w32 _ hj]
        have hstep : ∀ (k : Nat) (_ : k < 4), ByteTag.Agrees env
            (if k < 4 then if k + immr % 32 / 8 < 4 then bv64Byte (st.fs.readReg64 rn) (k + immr % 32 / 8) else 0#8 else 0#8)
            (if k < 4 then if k + immr % 32 / 8 < 4 then bv64Byte (s.readReg64 rn) (k + immr % 32 / 8) else 0#8 else 0#8)
            (if k + immr % 32 / 8 < 4 then (getGprTag st.rm rn).getByte (k + immr % 32 / 8) else .concrete) := by
          intro k hk
          simp only [hk, ↓reduceIte]
          split
          · rename_i hlt; exact htn _ (by omega)
          · rfl
        match j with
        | 0 => exact hstep 0 (by omega) | 1 => exact hstep 1 (by omega)
        | 2 => exact hstep 2 (by omega) | 3 => exact hstep 3 (by omega)
        | 4 | 5 | 6 | 7 => simp [ByteTag.Agrees]
      · nomatch heval
  | BFM =>
    cases w with
    | W64 =>
      dsimp only at heval
      split at heval
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨hgt, hpos⟩, hlen⟩
        have hpos8 : 64 - immr % 64 = 8 * ((64 - immr % 64) / 8) := by omega
        have hlen8 : imms % 64 + 1 = 8 * ((imms % 64 + 1) / 8) := by omega
        have hge_f : ¬(imms % 64 ≥ immr % 64) := by omega
        have hsum : (64 - immr % 64) / 8 + (imms % 64 + 1) / 8 ≤ 8 := by omega
        have h1 : ∀ d v : BitVec 64, evalBitfield .W64 .BFM d v immr imms =
            (d &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 (8 * ((imms % 64 + 1) / 8)) - 1) <<< (8 * ((64 - immr % 64) / 8)))) |||
            ((v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (8 * ((imms % 64 + 1) / 8)) - 1)) <<< (8 * ((64 - immr % 64) / 8))) := by
          intro d v
          simp only [evalBitfield, hge_f, ← hpos8, ← hlen8,
            show (BitfieldOp.BFM == BitfieldOp.UBFM) = false by decide,
            show (BitfieldOp.BFM == BitfieldOp.SBFM) = false by decide,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [execBitfield]; refine writeGprChecked_sound (w := .W64) hag ?_ heval
        intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
        simp only [CpuState.readReg, FastState.readReg, h1, bv64Byte_bfi64 _ _ hsum hj]
        have hstep : ∀ (k : Nat) (hk : k < 8), ByteTag.Agrees env
            (if (64 - immr % 64) / 8 ≤ k ∧ k < (64 - immr % 64) / 8 + (imms % 64 + 1) / 8
             then bv64Byte (st.fs.readReg64 rn) (k - (64 - immr % 64) / 8) else bv64Byte (st.fs.readReg64 rd) k)
            (if (64 - immr % 64) / 8 ≤ k ∧ k < (64 - immr % 64) / 8 + (imms % 64 + 1) / 8
             then bv64Byte (s.readReg64 rn) (k - (64 - immr % 64) / 8) else bv64Byte (s.readReg64 rd) k)
            (if ((64 - immr % 64) / 8 ≤ k && k < (64 - immr % 64) / 8 + (imms % 64 + 1) / 8) = true
             then (getGprTag st.rm rn).getByte (k - (64 - immr % 64) / 8) else (getGprTag st.rm rd).getByte k) := by
          intro k hk
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          split
          · exact htn _ (by omega)
          · exact htd k hk
        match j with
        | 0 => exact hstep 0 (by omega) | 1 => exact hstep 1 (by omega)
        | 2 => exact hstep 2 (by omega) | 3 => exact hstep 3 (by omega)
        | 4 => exact hstep 4 (by omega) | 5 => exact hstep 5 (by omega)
        | 6 => exact hstep 6 (by omega) | 7 => exact hstep 7 (by omega)
      · nomatch heval
    | W32 =>
      dsimp only at heval
      split at heval
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨hir0, his8⟩, htn_c⟩
        have hrn_eq := relocAgrees_readReg64_concrete hag htn_c
        have h1 : ∀ d v : BitVec 64,
            ((evalBitfield .W32 .BFM ((d.truncate 32).zeroExtend 64) ((v.truncate 32).zeroExtend 64) immr imms).truncate 32).zeroExtend 64 =
            ((((d.truncate 32).zeroExtend 64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 32 + 1) - 1)) |||
              (((v.truncate 32).zeroExtend 64 >>> 0) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 32 + 1) - 1))).truncate 32).zeroExtend 64 := by
          intro d v
          simp only [evalBitfield, hir0,
            show (BitfieldOp.BFM == BitfieldOp.UBFM) = false by decide,
            show (BitfieldOp.BFM == BitfieldOp.SBFM) = false by decide,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_le,
            Nat.sub_zero, BitVec.ushiftRight_zero]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h32 : i < 32
          · simp [BitVec.truncate, BitVec.zeroExtend, hi, h32]
          · simp [BitVec.truncate, BitVec.zeroExtend, hi, h32]
        simp only [execBitfield]; refine writeGprChecked_sound (w := .W32) hag ?_ heval
        intro j hj; rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
        simp only [CpuState.readReg, CpuState.readReg32, FastState.readReg, FastState.readReg32,
          h1, bv64Byte_bfxil32 _ _ his8 hj]
        match j with
        | 0 =>
          simp only [↓reduceIte]
          exact bfxilByte0Tag_agrees (htd 0 (by decide)) (congrArg (fun v => bv64Byte v 0) hrn_eq)
        | 1 => simp only [Nat.reduceEqDiff, ↓reduceIte, show (1 : Nat) < 4 by decide]; exact htd 1 hj
        | 2 => simp only [Nat.reduceEqDiff, ↓reduceIte, show (2 : Nat) < 4 by decide]; exact htd 2 hj
        | 3 => simp only [Nat.reduceEqDiff, ↓reduceIte, show (3 : Nat) < 4 by decide]; exact htd 3 hj
        | 4 | 5 | 6 | 7 => simp [ByteTag.Agrees]
      · nomatch heval

/-! ## `condSelect`, `condCompareImm`, `condCompareReg` -/

@[expose] def relocEvalCondSelect (w : Width) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (st : RelocState) : Option RelocState :=
  match w, op with
  | .W64, .CSEL =>
    if ConditionHolds cond st.fs.pstate then
      writeGprChecked st .W64 rd (st.fs.readReg64 rn) (getGprTag st.rm rn)
    else
      writeGprChecked st .W64 rd (st.fs.readReg64 rm) (getGprTag st.rm rm)
  | .W64, .CSINC =>
    if ConditionHolds cond st.fs.pstate then
      writeGprChecked st .W64 rd (st.fs.readReg64 rn) (getGprTag st.rm rn)
    else
      let y := st.fs.readReg64 rm
      let tm := getGprTag st.rm rm
      if tm == .concrete then writeGprChecked st .W64 rd (y + 1#64) .concrete
      else match RegTag.asWholePtr st.rm.regions y tm with
        | some (r, off) => writeGprChecked st .W64 rd (y + 1#64) (.ptr r (off + 1#64))
        | none => none
  | _, _ => none

theorem relocEvalCondSelect_sound {w : Width} {op : CondSelectOp} {rd rn rm : Reg}
    {cond : CondCode} {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalCondSelect w op rd rn rm cond st = some st') :
    RelocAgrees st' env (execCondSelect w op rd rn rm cond s) := by
  cases w with
  | W32 => nomatch heval
  | W64 =>
    cases op with
    | CSINV | CSNEG => nomatch heval
    | CSEL =>
      unfold relocEvalCondSelect at heval; dsimp only at heval
      simp only [execCondSelect, CpuState.readReg, ← hag.pstate]
      split at heval <;> rename_i hc <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
      · exact writeGprChecked_sound (w := .W64) hag (relocAgrees_readReg64 hag rn) heval
      · exact writeGprChecked_sound (w := .W64) hag (relocAgrees_readReg64 hag rm) heval
    | CSINC =>
      unfold relocEvalCondSelect at heval; dsimp only at heval
      simp only [execCondSelect, CpuState.readReg, ← hag.pstate]
      split at heval <;> rename_i hc <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
      · exact writeGprChecked_sound (w := .W64) hag (relocAgrees_readReg64 hag rn) heval
      · split at heval
        · rename_i htm_b; rw [relocAgrees_readReg64_concrete hag (beq_iff_eq.mp htm_b)]
          exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_concrete_iff.mpr rfl) heval
        · cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
          | none => rw [hptr] at heval; nomatch heval
          | some p =>
            rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
            rw [relocAgrees_readReg64_asWholePtr hag hptr]
            exact writeGprChecked_sound (w := .W64) hag (regTag_agrees_ptr_iff.mpr (BitVec.add_assoc _ _ _)) heval

@[expose] def relocEvalCondCompareImm (w : Width) (isSub : Bool) (rn : Reg)
    (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : CondCode) (st : RelocState) : Option RelocState :=
  if !ConditionHolds cond st.fs.pstate then
    some { st with fs := (st.fs.setPState (PState.ofBits4 nzcv)).advancePC }
  else match w with
  | .W64 =>
    match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
    | some (r, off) =>
      if r < st.rm.regions.length && off.toNat < 2 ^ 32 then
        if !isSub && imm5.toNat > 0 then
          some { st with fs := (st.fs.setPState { n := false, z := false, c := false, v := false }).advancePC }
        else if isSub then
          some { st with fs := (st.fs.setPState { n := false, z := false, c := true, v := false }).advancePC }
        else none
      else none
    | none => none
  | .W32 => none

theorem relocEvalCondCompareImm_sound {w : Width} {isSub : Bool} {rn : Reg}
    {imm5 : BitVec 5} {nzcv : BitVec 4} {cond : CondCode} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalCondCompareImm w isSub rn imm5 nzcv cond st = some st') :
    RelocAgrees st' env (execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s) := by
  unfold relocEvalCondCompareImm at heval
  simp only [execCondCompare, ← hag.pstate]
  by_cases hc : ConditionHolds cond st.fs.pstate = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases w with
    | W32 => nomatch heval
    | W64 =>
      dsimp only at heval
      cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
      | none => rw [hptr] at heval; nomatch heval
      | some p =>
        rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
        split at heval
        · rename_i hbnds; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnds
          have ⟨_, hlo, hhi⟩ := env_ptr_toNat_bounds hag.regionsValid hag.envValid hbnds.1 hbnds.2
          have hrn := relocAgrees_readReg64_asWholePtr hag hptr
          have himm_lt : (imm5.zeroExtend 64).toNat < 2 ^ 24 := by
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; have := imm5.isLt; omega
          have himm_min : (imm5.zeroExtend 64).toNat < Arm64.MMAP_MIN_ADDR := by
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
            have : Arm64.MMAP_MIN_ADDR = 65536 := rfl; have := imm5.isLt; omega
          cases isSub with
          | false =>
            split at heval
            · injection heval with hst; subst hst
              simp only [Bool.false_eq_true, ↓reduceIte, evalAddSub, CpuState.readReg, hrn,
                addWithCarry64_ptr_adds hlo hhi himm_lt]
              exact relocAgrees_advancePC (relocAgrees_setPState hag _)
            · simp only [Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
          | true =>
            simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at heval; subst heval
            simp only [↓reduceIte, evalAddSub, CpuState.readReg, hrn,
              addWithCarry64_ptr_subs hlo hhi himm_min]
            exact relocAgrees_advancePC (relocAgrees_setPState hag _)
        · nomatch heval
  · have hcf : ConditionHolds cond st.fs.pstate = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval; exact relocAgrees_advancePC (relocAgrees_setPState hag _)

@[expose] def relocEvalCondCompareReg (w : Width) (isSub : Bool) (rn rm : Reg)
    (nzcv : BitVec 4) (cond : CondCode) (st : RelocState) : Option RelocState :=
  if !ConditionHolds cond st.fs.pstate then
    some { st with fs := (st.fs.setPState (PState.ofBits4 nzcv)).advancePC }
  else match w, isSub with
  | .W64, true =>
    match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn),
          RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
    | some (r1, o1), some (r2, o2) =>
      if r1 == r2 && r1 < st.rm.regions.length && o1.toNat < 2 ^ 32 && o2.toNat < 2 ^ 32 then
        let (_, optPs) := evalAddSub .W64 .SUBS o1 o2 none
        some { st with fs := (applyOptPStateFs st.fs optPs).advancePC }
      else none
    | _, _ => none
  | _, _ => none

theorem relocEvalCondCompareReg_sound {w : Width} {isSub : Bool} {rn rm : Reg}
    {nzcv : BitVec 4} {cond : CondCode} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalCondCompareReg w isSub rn rm nzcv cond st = some st') :
    RelocAgrees st' env (execCondCompare w isSub false rn 0#64 rm nzcv cond s) := by
  unfold relocEvalCondCompareReg at heval
  simp only [execCondCompare, ← hag.pstate]
  by_cases hc : ConditionHolds cond st.fs.pstate = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases w with
    | W32 => nomatch heval
    | W64 =>
      cases isSub with
      | false => nomatch heval
      | true =>
        dsimp only at heval
        cases hp1 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
        | none => rw [hp1] at heval; nomatch heval
        | some p1 =>
          cases hp2 : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rm) (getGprTag st.rm rm) with
          | none => rw [hp1, hp2] at heval; nomatch heval
          | some p2 =>
            rcases p1 with ⟨r1, o1⟩; rcases p2 with ⟨r2, o2⟩
            rw [hp1, hp2] at heval; dsimp only at heval
            split at heval
            · rename_i hbnds; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbnds
              rcases hbnds with ⟨⟨⟨rfl, hr1⟩, ho1⟩, ho2⟩
              injection heval with hst; subst hst
              have hb := hag.envValid.bounds r1 hr1; have he := hag.regionsValid.entries r1 hr1
              have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
              have hrn := relocAgrees_readReg64_asWholePtr hag hp1
              have hrm := relocAgrees_readReg64_asWholePtr hag hp2
              simp only [↓reduceIte, evalAddSub, applyOptPStateFs, CpuState.readReg, hrn, hrm,
                addWithCarry64_same_base_subs (by omega : (env r1).toNat < 2 ^ 48) ho1 ho2]
              exact relocAgrees_advancePC (relocAgrees_setPState hag _)
            · nomatch heval
  · have hcf : ConditionHolds cond st.fs.pstate = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval; exact relocAgrees_advancePC (relocAgrees_setPState hag _)

/-! ## `cbz` and `tbz` -/

@[expose] def relocEvalCbz (w : Width) (isNotZero : Bool) (rt : Reg) (offset : BitVec 64)
    (st : RelocState) : Option RelocState :=
  match w with
  | .W32 => none
  | .W64 =>
    match RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
    | some (r, off) =>
      if r < st.rm.regions.length && off.toNat < 2 ^ 32 then
        some { st with fs := if isNotZero then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC }
      else none
    | none => none

theorem relocEvalCbz_sound {w : Width} {isNotZero : Bool} {rt : Reg} {offset : BitVec 64}
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalCbz w isNotZero rt offset st = some st') :
    RelocAgrees st' env (execInstPure (.cbz w isNotZero rt offset) s) := by
  cases w with
  | W32 => nomatch heval
  | W64 =>
    unfold relocEvalCbz at heval; dsimp only at heval
    cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
    | none => rw [hptr] at heval; nomatch heval
    | some p =>
      rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
      split at heval
      · rename_i hbnds; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnds
        injection heval with hst; subst hst
        have hrt := relocAgrees_readReg64_asWholePtr hag hptr
        have hbeq : (env r + off == 0#64) = false :=
          beq_false_of_ne (ptr_ne_zero_of_bounds hag.regionsValid hag.envValid hbnds.1 hbnds.2)
        simp only [execInstPure, CpuState.readReg, hrt, hbeq]
        cases isNotZero
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact relocAgrees_advancePC hag
        · simp only [↓reduceIte, ← hag.pc]; exact relocAgrees_setPC hag _
      · nomatch heval

@[expose] def relocEvalTbz (isNotZero : Bool) (rt : Reg) (bitPos : Nat) (offset : BitVec 64)
    (st : RelocState) : Option RelocState :=
  let x := st.fs.readReg64 rt
  let tt := getGprTag st.rm rt
  match RegTag.asWholePtr st.rm.regions x tt with
  | some (r, off) =>
    if r < st.rm.regions.length && bitPos < 12 then
      some { st with fs := if off.getLsbD bitPos == isNotZero
                           then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC }
    else none
  | none =>
    if bitPos < 64 then
      let ok := match tt.getByte (bitPos / 8) with
        | .concrete => true
        | .masked m => m.getLsbD (bitPos % 8)
        | .ptrByte _ _ _ => false
      if ok then
        some { st with fs := if x.getLsbD bitPos == isNotZero
                             then st.fs.setPC (st.fs.pc + offset) else st.fs.advancePC }
      else none
    else none

theorem relocEvalTbz_sound {w : Width} {isNotZero : Bool} {rt : Reg} {bitPos : Nat}
    {offset : BitVec 64} {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalTbz isNotZero rt bitPos offset st = some st') :
    RelocAgrees st' env (execInstPure (.tbz w isNotZero rt bitPos offset) s) := by
  unfold relocEvalTbz at heval; dsimp only at heval
  cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rt) (getGprTag st.rm rt) with
  | some p =>
    rcases p with ⟨r, off⟩; rw [hptr] at heval; dsimp only at heval
    split at heval
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection heval with hst; subst hst
      have hrt := relocAgrees_readReg64_asWholePtr hag hptr
      have hmod : (env r).toNat % 4096 = 0 := (hag.envValid.bounds r hc.1).2.1
      have hbit := add_getLsbD_lt_12 (b := off) hmod hc.2
      simp only [execInstPure, hrt, hbit, ← hag.pc]
      split
      · exact relocAgrees_setPC hag _
      · exact relocAgrees_advancePC hag
    · nomatch heval
  | none =>
    rw [hptr] at heval; dsimp only at heval
    split at heval
    · rename_i hlt
      cases ht : (getGprTag st.rm rt).getByte (bitPos / 8) with
      | concrete =>
        rw [ht] at heval; simp only [↓reduceIte, Option.some.injEq] at heval; subst heval
        have hbit : (s.readReg64 rt).getLsbD bitPos = (st.fs.readReg64 rt).getLsbD bitPos :=
          tbz_bit_eq_of_byteTag (relocAgrees_readReg64 hag rt) hlt (by rw [ht]; trivial)
        simp only [execInstPure, hbit, ← hag.pc]
        split
        · exact relocAgrees_setPC hag _
        · exact relocAgrees_advancePC hag
      | masked m =>
        rw [ht] at heval; dsimp only at heval
        split at heval
        · rename_i hok; injection heval with hst; subst hst
          have hbit : (s.readReg64 rt).getLsbD bitPos = (st.fs.readReg64 rt).getLsbD bitPos :=
            tbz_bit_eq_of_byteTag (relocAgrees_readReg64 hag rt) hlt (by rw [ht]; exact hok)
          simp only [execInstPure, hbit, ← hag.pc]
          split
          · exact relocAgrees_setPC hag _
          · exact relocAgrees_advancePC hag
        · nomatch heval
      | ptrByte _ _ _ =>
        rw [ht] at heval; simp only [Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
    · nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCtrl
