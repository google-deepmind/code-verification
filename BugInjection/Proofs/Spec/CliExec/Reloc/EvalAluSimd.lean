/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
import BugInjection.Proofs.Spec.CliExec.FastState
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes

/-!
# Tagged SIMD Move Evaluators (`Reloc.EvalAluSimd`)

Per-instruction tagged evaluators and soundness theorems for `simdThreeSame`
(`mov vd.16b, vn.16b`), 64-bit `fmovGprVec`, and 64-bit `simdInsDup`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd

public section

set_option autoImplicit false

open Arm64 (CpuState Reg State execInstPure)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RelocAgrees RelocState VRegTag getGprTag getVRegTag regTag_agrees_concrete_iff
  setGprTag setVRegTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore (
  reg_fromZRBits_ne_sp relocAgrees_advancePC relocAgrees_readReg64
  relocAgrees_writeReg64 relocAgrees_writeVReg128 vregTag_mkNorm_agrees
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes (
  bv128_append_hi bv128_append_lo bv128_extractLsb_64 bv128_zeroExtend_hi
  bv128_zeroExtend_lo simd_dup2d_eq simd_getLane64_0 simd_getLane64_1
  simd_ins64_0 simd_ins64_1
)

/-! ## `simdThreeSame` (`mov vd.16b, vn.16b`) -/

@[expose] def relocEvalSimdThreeSame (q u : Bool) (size : BitVec 2) (rm opcode rn rd : BitVec 5)
    (st : RelocState) : Option RelocState :=
  if q && !u && size == 0b10#2 && opcode == 0b00011#5 && rn == rm then
    some { fs := (st.fs.writeVReg128 rd (st.fs.readVReg128 rn)).advancePC
         , rm := setVRegTag st.rm rd (getVRegTag st.rm rn) }
  else none

theorem relocEvalSimdThreeSame_sound {q u : Bool} {size : BitVec 2} {rm opcode rn rd : BitVec 5}
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State} (hag : RelocAgrees st env s)
    (heval : relocEvalSimdThreeSame q u size rm opcode rn rd st = some st') :
    RelocAgrees st' env (execInstPure (.simdThreeSame q u size rm opcode rn rd) s) := by
  unfold relocEvalSimdThreeSame at heval
  split at heval
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    injection heval with hst; subst hst
    simp only [execInstPure, beq_self_eq_true, ↓reduceIte, BitVec.or_self]
    exact relocAgrees_advancePC (relocAgrees_writeVReg128 hag rd _ _ _ (hag.vregAgrees rn))
  · nomatch heval

/-! ## 64-bit `fmovGprVec` -/

@[expose] def relocEvalFmovGprVec (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : BitVec 5) (st : RelocState) : Option RelocState :=
  if opcode == 0b110#3 && sf && ftype == 0b01#2 && rmode == 0b00#2 then
    let dstReg := Reg.fromZRBits rd
    some { fs := (st.fs.writeReg64 dstReg (st.fs.readVReg64 rn)).advancePC
         , rm := setGprTag st.rm dstReg (getVRegTag st.rm rn).lo }
  else if opcode == 0b110#3 && sf && ftype == 0b10#2 && rmode == 0b01#2 then
    let dstReg := Reg.fromZRBits rd
    some { fs := (st.fs.writeReg64 dstReg ((st.fs.readVReg128 rn).extractLsb' 64 64)).advancePC
         , rm := setGprTag st.rm dstReg (getVRegTag st.rm rn).hi }
  else if opcode == 0b111#3 && sf && ftype == 0b01#2 && rmode == 0b00#2 then
    let srcReg := Reg.fromZRBits rn
    some { fs := (st.fs.writeVReg64 rd (st.fs.readReg64 srcReg)).advancePC
         , rm := setVRegTag st.rm rd (VRegTag.mkNorm (getGprTag st.rm srcReg) .concrete) }
  else if opcode == 0b111#3 && sf && ftype == 0b10#2 && rmode == 0b01#2 then
    let srcReg := Reg.fromZRBits rn
    let val := st.fs.readReg64 srcReg ++ (st.fs.readVReg128 rd).truncate 64
    some { fs := (st.fs.writeVReg128 rd val).advancePC
         , rm := setVRegTag st.rm rd (VRegTag.mkNorm (getVRegTag st.rm rd).lo (getGprTag st.rm srcReg)) }
  else none

theorem relocEvalFmovGprVec_sound {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3}
    {rn rd : BitVec 5} {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalFmovGprVec sf ftype rmode opcode rn rd st = some st') :
    RelocAgrees st' env (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s) := by
  unfold relocEvalFmovGprVec at heval
  split at heval
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; injection heval with hst; subst hst
    simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, CpuState.readVReg64]
    exact relocAgrees_advancePC (relocAgrees_writeReg64 hag (Reg.fromZRBits rd) _ _ _
      (hag.vregAgrees rn).1 (fun h => absurd h (reg_fromZRBits_ne_sp rd)))
  · split at heval
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; injection heval with hst; subst hst
      simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, bv128_extractLsb_64, show (0b10#2 == 0b01#2) = false by decide]
      exact relocAgrees_advancePC (relocAgrees_writeReg64 hag (Reg.fromZRBits rd) _ _ _
        (hag.vregAgrees rn).2 (fun h => absurd h (reg_fromZRBits_ne_sp rd)))
    · split at heval
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; injection heval with hst; subst hst
        simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, CpuState.writeVReg64, show (0b111#3 == 0b110#3) = false by decide]
        refine relocAgrees_advancePC (relocAgrees_writeVReg128 hag rd _ _ _ ?_)
        exact vregTag_mkNorm_agrees
          (by rw [bv128_zeroExtend_lo, bv128_zeroExtend_lo]; exact relocAgrees_readReg64 hag _)
          (by rw [bv128_zeroExtend_hi, bv128_zeroExtend_hi]; exact regTag_agrees_concrete_iff.mpr rfl)
      · split at heval
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; injection heval with hst; subst hst
          simp only [execInstPure, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, show (0b111#3 == 0b110#3) = false by decide,
            show (0b10#2 == 0b01#2) = false by decide]
          refine relocAgrees_advancePC (relocAgrees_writeVReg128 hag rd _ _ _ ?_)
          exact vregTag_mkNorm_agrees
            (by rw [bv128_append_lo, bv128_append_lo]; exact (hag.vregAgrees rd).1)
            (by rw [bv128_append_hi, bv128_append_hi]; exact relocAgrees_readReg64 hag _)
        · nomatch heval

/-! ## 64-bit `simdInsDup` -/

@[expose] def relocEvalSimdInsDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (st : RelocState) : Option RelocState :=
  if q && (imm5 == 0b01000#5 || imm5 == 0b11000#5) then
    let dstHi := imm5 == 0b11000#5
    if !op && imm4 == 0b0001#4 then
      let srcReg := Reg.fromZRBits rn
      let e := st.fs.readReg64 srcReg; let t := getGprTag st.rm srcReg
      some { fs := (st.fs.writeVReg128 rd (e ++ e)).advancePC, rm := setVRegTag st.rm rd (VRegTag.mkNorm t t) }
    else if !op && imm4 == 0b0011#4 then
      let srcReg := Reg.fromZRBits rn
      let e := st.fs.readReg64 srcReg; let t := getGprTag st.rm srcReg
      let vd := st.fs.readVReg128 rd; let tv := getVRegTag st.rm rd
      let val := if dstHi then e ++ vd.truncate 64 else (vd >>> 64).truncate 64 ++ e
      let tag := if dstHi then VRegTag.mkNorm tv.lo t else VRegTag.mkNorm t tv.hi
      some { fs := (st.fs.writeVReg128 rd val).advancePC, rm := setVRegTag st.rm rd tag }
    else if !op && imm4 == 0b0111#4 then
      let dstReg := Reg.fromZRBits rd
      let vn := st.fs.readVReg128 rn; let tv := getVRegTag st.rm rn
      let e := if dstHi then (vn >>> 64).truncate 64 else vn.truncate 64
      let t := if dstHi then tv.hi else tv.lo
      some { fs := (st.fs.writeReg64 dstReg e).advancePC, rm := setGprTag st.rm dstReg t }
    else none
  else none

theorem relocEvalSimdInsDup_sound {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    {rn rd : BitVec 5} {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (heval : relocEvalSimdInsDup q op imm5 imm4 rn rd st = some st') :
    RelocAgrees st' env (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s) := by
  unfold relocEvalSimdInsDup at heval
  split at heval
  · rename_i hq5; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hq5
    rcases hq5 with ⟨rfl, himm5⟩
    split at heval
    · rename_i h1; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      rcases h1 with ⟨rfl, rfl⟩; injection heval with hst; subst hst
      rcases himm5 with rfl | rfl <;>
      · simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b01000#5) == 0#4) = false by decide,
          show (BitVec.extractLsb' 0 4 (0b11000#5) == 0#4) = false by decide,
          show (BitVec.extractLsb' 0 1 (0b01000#5) == 1#1) = false by decide,
          show (BitVec.extractLsb' 0 1 (0b11000#5) == 1#1) = false by decide,
          show (BitVec.extractLsb' 0 2 (0b01000#5) == 2#2) = false by decide,
          show (BitVec.extractLsb' 0 2 (0b11000#5) == 2#2) = false by decide,
          show (BitVec.extractLsb' 0 3 (0b01000#5) == 4#3) = false by decide,
          show (BitVec.extractLsb' 0 3 (0b11000#5) == 4#3) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
          beq_self_eq_true, Bool.and_true, simd_dup2d_eq]
        refine relocAgrees_advancePC (relocAgrees_writeVReg128 hag rd _ _ _ ?_)
        exact vregTag_mkNorm_agrees
          (by rw [bv128_append_lo, bv128_append_lo]; exact relocAgrees_readReg64 hag _)
          (by rw [bv128_append_hi, bv128_append_hi]; exact relocAgrees_readReg64 hag _)
    · split at heval
      · rename_i h2; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
        rcases h2 with ⟨rfl, rfl⟩; injection heval with hst; subst hst
        rcases himm5 with rfl | rfl
        · simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b01000#5) == 0#4) = false by decide,
            show (BitVec.extractLsb' 0 1 (0b01000#5) == 1#1) = false by decide,
            show (BitVec.extractLsb' 0 2 (0b01000#5) == 2#2) = false by decide,
            show (BitVec.extractLsb' 0 3 (0b01000#5) == 4#3) = false by decide,
            show (BitVec.toNat (0b01000#5) >>> 4) = 0 by decide,
            show (0b01000#5 == 0b11000#5) = false by decide,
            show (64 == 8) = false by decide, show (64 == 16) = false by decide,
            show (64 == 32) = false by decide,
            show (0b0011#4 == 0b0001#4) = false by decide, show (0b0011#4 == 0b0000#4) = false by decide,
            Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
            Bool.and_false, beq_self_eq_true, Bool.and_true, simd_ins64_0]
          refine relocAgrees_advancePC (relocAgrees_writeVReg128 hag rd _ _ _ ?_)
          exact vregTag_mkNorm_agrees
            (by rw [bv128_append_lo, bv128_append_lo]; exact relocAgrees_readReg64 hag _)
            (by rw [bv128_append_hi, bv128_append_hi]; exact (hag.vregAgrees rd).2)
        · simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b11000#5) == 0#4) = false by decide,
            show (BitVec.extractLsb' 0 1 (0b11000#5) == 1#1) = false by decide,
            show (BitVec.extractLsb' 0 2 (0b11000#5) == 2#2) = false by decide,
            show (BitVec.extractLsb' 0 3 (0b11000#5) == 4#3) = false by decide,
            show (BitVec.toNat (0b11000#5) >>> 4) = 1 by decide,
            show (64 == 8) = false by decide, show (64 == 16) = false by decide,
            show (64 == 32) = false by decide,
            show (0b0011#4 == 0b0001#4) = false by decide, show (0b0011#4 == 0b0000#4) = false by decide,
            Nat.one_mul, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
            Bool.and_false, beq_self_eq_true, Bool.and_true, simd_ins64_1]
          refine relocAgrees_advancePC (relocAgrees_writeVReg128 hag rd _ _ _ ?_)
          exact vregTag_mkNorm_agrees
            (by rw [bv128_append_lo, bv128_append_lo]; exact (hag.vregAgrees rd).1)
            (by rw [bv128_append_hi, bv128_append_hi]; exact relocAgrees_readReg64 hag _)
      · split at heval
        · rename_i h3; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
          rcases h3 with ⟨rfl, rfl⟩; injection heval with hst; subst hst
          rcases himm5 with rfl | rfl
          · simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b01000#5) == 0#4) = false by decide,
              show (BitVec.extractLsb' 0 1 (0b01000#5) == 1#1) = false by decide,
              show (BitVec.extractLsb' 0 2 (0b01000#5) == 2#2) = false by decide,
              show (BitVec.extractLsb' 0 3 (0b01000#5) == 4#3) = false by decide,
              show (BitVec.toNat (0b01000#5) >>> 4) = 0 by decide,
              show (0b01000#5 == 0b11000#5) = false by decide,
              show (64 == 8) = false by decide, show (64 == 16) = false by decide,
              show (64 == 32) = false by decide,
              show (0b0111#4 == 0b0001#4) = false by decide, show (0b0111#4 == 0b0000#4) = false by decide,
              show (0b0111#4 == 0b0011#4) = false by decide,
              Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
              beq_self_eq_true, Bool.and_true, Bool.true_or, simd_getLane64_0, CpuState.writeReg]
            exact relocAgrees_advancePC (relocAgrees_writeReg64 hag (Reg.fromZRBits rd) _ _ _
              (hag.vregAgrees rn).1 (fun h => absurd h (reg_fromZRBits_ne_sp rd)))
          · simp only [execInstPure, show (BitVec.extractLsb' 0 4 (0b11000#5) == 0#4) = false by decide,
              show (BitVec.extractLsb' 0 1 (0b11000#5) == 1#1) = false by decide,
              show (BitVec.extractLsb' 0 2 (0b11000#5) == 2#2) = false by decide,
              show (BitVec.extractLsb' 0 3 (0b11000#5) == 4#3) = false by decide,
              show (BitVec.toNat (0b11000#5) >>> 4) = 1 by decide,
              show (64 == 8) = false by decide, show (64 == 16) = false by decide,
              show (64 == 32) = false by decide,
              show (0b0111#4 == 0b0001#4) = false by decide, show (0b0111#4 == 0b0000#4) = false by decide,
              show (0b0111#4 == 0b0011#4) = false by decide,
              Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
              beq_self_eq_true, Bool.and_true, Bool.true_or, simd_getLane64_1, CpuState.writeReg]
            exact relocAgrees_advancePC (relocAgrees_writeReg64 hag (Reg.fromZRBits rd) _ _ _
              (hag.vregAgrees rn).2 (fun h => absurd h (reg_fromZRBits_ne_sp rd)))
        · nomatch heval
  · nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluSimd
