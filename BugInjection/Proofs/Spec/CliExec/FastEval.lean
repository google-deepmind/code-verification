/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd

/-!
# Closure-Free SIMD Three-Same, Two-Reg, Across-Lanes, PMULL, and `fastEvalInst`

Completes the SIMD/FP and carry-ALU evaluators and defines top-level `fastEvalInst` with
`Arm64.Program.evalInst` soundness (`fastEvalInst_sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastEval

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar

def fastExecSimdThreeSame (q u : Bool) (size : BitVec 2) (rm opcode rn rd : BitVec 5)
    (fs : FastState) : Option FastState :=
  let vn := fs.readVReg128 rn
  let vm := fs.readVReg128 rm
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  let truncQ (v : BitVec 128) : BitVec 128 := if q then v else (v.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 then
    match u, size with
    | false, 0b00#2 => some (fs.writeVReg128 rd (truncQ (vn &&& vm))).advancePC
    | false, 0b01#2 => some (fs.writeVReg128 rd (truncQ (vn &&& ~~~vm))).advancePC
    | false, 0b10#2 => some (fs.writeVReg128 rd (truncQ (vn ||| vm))).advancePC
    | false, 0b11#2 => some (fs.writeVReg128 rd (truncQ (vn ||| ~~~vm))).advancePC
    | true,  0b00#2 => some (fs.writeVReg128 rd (truncQ (vn ^^^ vm))).advancePC
    | true,  0b01#2 =>
      some (fs.writeVReg128 rd (truncQ (((vn ^^^ vm) &&& fs.readVReg128 rd) ^^^ vm))).advancePC
    | _, _ =>
      fastApplySimdSatResult fs rd
        (fastEvalSimdThreeSameExt q u size opcode (fs.readVReg128 rd) vn vm)
        (evalSimdThreeSameExtSatFlags q u size opcode vn vm)
  else if size == 0b11#2 && !q then
    fastApplySimdSatResult fs rd
      (fastEvalSimdThreeSameExt q u size opcode (fs.readVReg128 rd) vn vm)
      (evalSimdThreeSameExtSatFlags q u size opcode vn vm)
  else if opcode == 0b10000#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b => if u then a - b else a + b)
    some (fs.writeVReg128 rd res).advancePC
  else if opcode == 0b10001#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let cond := if u then a == b else (a &&& b) != 0#128
      if cond then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if opcode == 0b00111#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ule b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ule (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if opcode == 0b00110#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ult b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ult (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if opcode == 0b01000#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let shByte : BitVec 8 := b.truncate 8
      let shInt : Int := shByte.toInt
      if shInt >= 0 then
        let amt := shInt.toNat
        if amt >= esize then 0#128 else (a <<< amt) &&& laneMask
      else
        let amt := (-shInt).toNat
        if u || !a.getLsbD (esize - 1) then
          if amt >= esize then 0#128 else a >>> amt
        else
          if amt >= esize then laneMask
          else ((a >>> amt) ||| (laneMask <<< (esize - amt))) &&& laneMask)
    some (fs.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b10111#5 then
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let pairLane (i : Nat) : BitVec 128 :=
      let src := if i < half then vn else vm
      let j := if i < half then i else i - half
      (getSimdLane src esize (2 * j) + getSimdLane src esize (2 * j + 1)) &&& laneMask
    let res : BitVec 128 :=
      fastRangeLoop 0 elems 0#128 fun i acc =>
        acc ||| (pairLane i <<< (i * esize))
    some (fs.writeVReg128 rd res).advancePC
  else
    fastApplySimdSatResult fs rd
      (fastEvalSimdThreeSameExt q u size opcode (fs.readVReg128 rd) vn vm)
      (evalSimdThreeSameExtSatFlags q u size opcode vn vm)

private theorem bv2_eq_3_of_ne {s : BitVec 2}
    (h0 : s ≠ 0b00#2) (h1 : s ≠ 0b01#2) (h2 : s ≠ 0b10#2) : s = 0b11#2 := by
  apply BitVec.eq_of_toNat_eq
  change s.toNat = 3
  have := s.isLt
  have : s.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have : s.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have : s.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  omega

theorem fastExecSimdThreeSame_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {q u : Bool} {size : BitVec 2} {rm opcode rn rd : BitVec 5}
    (heval : fastExecSimdThreeSame q u size rm opcode rn rd fs = some fs') :
    fs'.Agrees (execInstPure (.simdThreeSame q u size rm opcode rn rd) s) := by
  unfold fastExecSimdThreeSame at heval
  simp only [fastZipSimdLanes_eq, fastRangeLoop_eq_forIn, fastEvalSimdThreeSameExt_eq] at heval
  rw [FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rm,
      FastState.readVReg128_eq h rd] at heval
  simp only [execInstPure]
  by_cases h1 : (opcode == 0b00011#5) = true
  · simp only [h1, ↓reduceIte] at heval ⊢
    cases u with
    | false =>
      by_cases hs0 : size = 0b00#2
      · subst hs0; simp only [Option.some.injEq] at heval; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · by_cases hs1 : size = 0b01#2
        · subst hs1; simp only [Option.some.injEq] at heval; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · by_cases hs2 : size = 0b10#2
          · subst hs2; simp only [Option.some.injEq] at heval; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
          · have hs3 := bv2_eq_3_of_ne hs0 hs1 hs2
            subst hs3; simp only [Option.some.injEq] at heval; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
    | true =>
      by_cases hs0 : size = 0b00#2
      · subst hs0; simp only [Option.some.injEq] at heval; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · by_cases hs1 : size = 0b01#2
        · subst hs1; simp only [Option.some.injEq] at heval; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · by_cases hs2 : size = 0b10#2
          · subst hs2
            exact fastApplySimdSatResult_sound h rd _ _ heval
          · have hs3 := bv2_eq_3_of_ne hs0 hs1 hs2
            subst hs3
            exact fastApplySimdSatResult_sound h rd _ _ heval
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (size == 0b11#2 && !q) = true
    · simp only [h2, ↓reduceIte] at heval ⊢
      exact fastApplySimdSatResult_sound h rd _ _ heval
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h3 : (opcode == 0b10000#5) = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : (opcode == 0b10001#5) = true
        · simp only [h4, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : (opcode == 0b00111#5) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases h6 : (opcode == 0b00110#5) = true
            · simp only [h6, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases h7 : (opcode == 0b01000#5) = true
              · simp only [h7, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                by_cases h8 : (!u && opcode == 0b10111#5) = true
                · simp only [h8, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  exact fastApplySimdSatResult_sound h rd _ _ heval

def fastExecSimdTwoRegMisc (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (fs : FastState) : Option FastState :=
  let vn := fs.readVReg128 rn
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  if !u && opcode == 0b00000#5 && size != 0b11#2 then
    let subLanes := 64 / esize
    let m64 : BitVec 64 := (1#64 <<< esize) - 1#64
    let revDword (d : BitVec 64) : BitVec 64 :=
      fastRangeLoop 0 subLanes 0#64 fun i acc =>
        let elem := (d >>> (i * esize)) &&& m64
        acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    let lo := revDword (vn.truncate 64)
    let hi := if q then revDword (vn.extractLsb' 64 64) else 0#64
    some (fs.writeVReg128 rd (hi ++ lo)).advancePC
  else if u && opcode == 0b00000#5 && size.toNat < 2 then
    let subLanes := 32 / esize
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    let revWord (w : BitVec 32) : BitVec 32 :=
      fastRangeLoop 0 subLanes 0#32 fun i acc =>
        let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
        acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    let w0 := revWord (vn.extractLsb' 0 32)
    let w1 := revWord (vn.extractLsb' 32 32)
    let w2 := if q then revWord (vn.extractLsb' 64 32) else 0#32
    let w3 := if q then revWord (vn.extractLsb' 96 32) else 0#32
    some (fs.writeVReg128 rd (w3 ++ w2 ++ w1 ++ w0)).advancePC
  else if !u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      if !a.getLsbD (esize - 1) && a != 0#128 then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      if !a.getLsbD (esize - 1) then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a => if a == 0#128 then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      if a.getLsbD (esize - 1) || a == 0#128 then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b01010#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      if a.getLsbD (esize - 1) then laneMask else 0#128)
    some (fs.writeVReg128 rd res).advancePC
  else if u && opcode == 0b00101#5 && size == 0b00#2 then
    let raw := ~~~vn
    let res := if q then raw else (raw.truncate 64).zeroExtend 128
    some (fs.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b00101#5 && size == 0b00#2 then
    let res := fastMapSimdLanes q 8 vn (fun a =>
      BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))
    some (fs.writeVReg128 rd res).advancePC
  else
    let vd := fs.readVReg128 rd
    fastApplySimdSatResult fs rd
      (fastEvalSimdTwoRegMiscExt q u size opcode vd vn)
      (evalSimdTwoRegMiscExtSatFlags q u size opcode vd vn)

theorem fastExecSimdTwoRegMisc_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {q u : Bool} {size : BitVec 2} {opcode rn rd : BitVec 5}
    (heval : fastExecSimdTwoRegMisc q u size opcode rn rd fs = some fs') :
    fs'.Agrees (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s) := by
  unfold fastExecSimdTwoRegMisc at heval
  simp only [fastMapSimdLanes_eq, fastRangeLoop_eq_forIn, fastEvalSimdTwoRegMiscExt_eq] at heval
  rw [FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rd] at heval
  simp only [execInstPure]
  by_cases h1 : ((!u && opcode == 0b00000#5) && size != 0b11#2) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : ((u && opcode == 0b00000#5) && decide (size.toNat < 2)) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h3 : ((!u && opcode == 0b01000#5) && !(size == 0b11#2 && !q)) = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : ((u && opcode == 0b01000#5) && !(size == 0b11#2 && !q)) = true
        · simp only [h4, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : ((!u && opcode == 0b01001#5) && !(size == 0b11#2 && !q)) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases h6 : ((u && opcode == 0b01001#5) && !(size == 0b11#2 && !q)) = true
            · simp only [h6, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases h7 : ((!u && opcode == 0b01010#5) && !(size == 0b11#2 && !q)) = true
              · simp only [h7, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                by_cases h8 : ((u && opcode == 0b00101#5) && size == 0b00#2) = true
                · simp only [h8, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  by_cases h9 : ((!u && opcode == 0b00101#5) && size == 0b00#2) = true
                  · simp only [h9, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                    exact fastApplySimdSatResult_sound h rd _ _ heval

def fastExecSimdAcrossLanes (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (fs : FastState) : Option FastState :=
  let vn := fs.readVReg128 rn
  let esize := 8 <<< size.toNat
  let numLanes := (if q then 128 else 64) / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  if u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2 then
    let maxVal : BitVec 128 :=
      fastRangeLoop 0 numLanes 0#128 fun i cur =>
        if BitVec.ult cur ((vn >>> (i * esize)) &&& mask) then
          (vn >>> (i * esize)) &&& mask
        else cur
    some (fs.writeVReg128 rd maxVal).advancePC
  else if opcode == 0b01100#5 || opcode == 0b11100#5 ||
      opcode == 0b01111#5 || opcode == 0b11111#5 then
    none
  else if (size == 0b10#2 && !q) || size == 0b11#2 then
    none
  else if opcode == 0b00011#5 || (!u && opcode == 0b11011#5) then
    let long := opcode == 0b00011#5
    let outBits := if long then 2 * esize else esize
    let outMask : BitVec 128 := (1#128 <<< outBits) - 1#128
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let total : BitVec 128 :=
      fastRangeLoop 0 numLanes 0#128 fun i acc =>
        let lane := (vn >>> (i * esize)) &&& mask
        let ext := if long && !u && (lane &&& signBit) != 0#128 then lane ||| ~~~mask else lane
        acc + ext
    some (fs.writeVReg128 rd (total &&& outMask)).advancePC
  else if opcode == 0b01010#5 || opcode == 0b11010#5 then
    let isMin := opcode == 0b11010#5
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ signBit
    let best : BitVec 128 :=
      fastRangeLoop 1 numLanes (vn &&& mask) fun i cur =>
        let lane := (vn >>> (i * esize)) &&& mask
        if (if isMin then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)) then
          lane
        else cur
    some (fs.writeVReg128 rd best).advancePC
  else
    none

theorem fastExecSimdAcrossLanes_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {q u : Bool} {size : BitVec 2} {opcode rn rd : BitVec 5}
    (heval : fastExecSimdAcrossLanes q u size opcode rn rd fs = some fs') :
    fs'.Agrees (execInstPure (.simdAcrossLanes q u size opcode rn rd) s) := by
  unfold fastExecSimdAcrossLanes at heval
  simp only [fastRangeLoop_eq_forIn, pure_yield_ite] at heval
  rw [FastState.readVReg128_eq h rn] at heval
  simp only [execInstPure]
  by_cases h1 : (((u && opcode == 0b01010#5) && !(size == 0b10#2 && !q)) &&
      size != 0b11#2) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (((opcode == 0b01100#5 || opcode == 0b11100#5) ||
        opcode == 0b01111#5) || opcode == 0b11111#5) = true
    · simp [h2] at heval
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h3 : ((size == 0b10#2 && !q) || size == 0b11#2) = true
      · simp [h3] at heval
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : (opcode == 0b00011#5 || (!u && opcode == 0b11011#5)) = true
        · simp only [h4, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : (opcode == 0b01010#5 || opcode == 0b11010#5) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
          · simp [h5] at heval

def fastExecSimdPmull (q is64 : Bool) (rm rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  some (fs.writeVReg128 rd
    (evalPmull q is64 (fs.readVReg128 rn) (fs.readVReg128 rm))).advancePC

theorem fastExecSimdPmull_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {q is64 : Bool} {rm rn rd : BitVec 5}
    (heval : fastExecSimdPmull q is64 rm rn rd fs = some fs') :
    fs'.Agrees (execInstPure (.simdPmull q is64 rm rn rd) s) := by
  simp only [fastExecSimdPmull, Option.some.injEq] at heval
  subst heval
  simp only [execInstPure, FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rm]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecAddSubCarry (w : Width) (op : AddSubOp) (rd rn rm : Reg) (fs : FastState) :
    Option FastState :=
  let x := fs.readReg w rn
  let y := fs.readReg w rm
  let (res, optPs) := evalAddSub w op x y (some fs.pstate.c)
  some (applyOptPState (fs.writeReg w rd res) optPs).advancePC

theorem fastExecAddSubCarry_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    {w : Width} {op : AddSubOp} {rd rn rm : Reg}
    (heval : fastExecAddSubCarry w op rd rn rm fs = some fs') :
    fs'.Agrees (execInstPure (.addSubCarry w op rd rn rm) s) := by
  simp only [fastExecAddSubCarry, Option.some.injEq] at heval
  subst heval
  simp only [execInstPure, execAddSubCarry, FastState.readReg_eq h, h.pstate]
  exact FastState.advancePC_agrees (applyOptPState_agrees (FastState.writeReg_agrees h w rd _) _)

/-- Evaluates a single AArch64 instruction on `FastState` without closure allocation. -/
def fastEvalInst (inst : Arm64.Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .addSubCarry w op rd rn rm =>
    fastExecAddSubCarry w op rd rn rm fs
  | .cas sz _acq _rel rs rn rt =>
    fastExecCas sz rs rn rt fs
  | .atomicRmw op sz _acq _rel rs rn rt =>
    fastExecAtomicRmw op sz rs rn rt fs
  | .ldapr sz rn rt =>
    fastExecLdapr sz rn rt fs
  | .ldrLit w signed rt offset =>
    fastExecLdrLit w signed rt offset fs
  | .ldrSimdLit sz vt offset =>
    fastExecLdrSimdLit sz vt offset fs
  | .hint _ =>
    some fs.advancePC
  | .prfm _ _ =>
    some fs.advancePC
  | .prfmLit _ _ =>
    some fs.advancePC
  | .aes op vd vn =>
    fastExecAes op vd vn fs
  | .cryptoSha2Reg opcode rn rd =>
    fastExecCryptoSha2Reg opcode rn rd fs
  | .cryptoSha3Reg opcode rm rn rd =>
    fastExecCryptoSha3Reg opcode rm rn rd fs
  | .cryptoSha512Reg2 rn rd =>
    fastExecCryptoSha512Reg2 rn rd fs
  | .cryptoSha512Reg3 opcode rm rn rd =>
    fastExecCryptoSha512Reg3 opcode rm rn rd fs
  | .cryptoSha3FourReg isBcax rm ra rn rd =>
    fastExecCryptoSha3FourReg isBcax rm ra rn rd fs
  | .cryptoXar rm imm6 rn rd =>
    fastExecCryptoXar rm imm6 rn rd fs
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    fastExecFmovGprVec sf ftype rmode opcode rn rd fs
  | .fpCompare ftype rm op rn opcode2 =>
    fastExecFpCompare ftype rm op rn opcode2 fs
  | .simdImmShift q op immh immb opc rn rd =>
    fastExecSimdImmShift q op immh immb opc rn rd fs
  | .simdInsDup q op imm5 imm4 rn rd =>
    fastExecSimdInsDup q op imm5 imm4 rn rd fs
  | .simdThreeSame q u size rm opcode rn rd =>
    fastExecSimdThreeSame q u size rm opcode rn rd fs
  | .simdTwoRegMisc q u size opcode rn rd =>
    fastExecSimdTwoRegMisc q u size opcode rn rd fs
  | .simdAcrossLanes q u size opcode rn rd =>
    fastExecSimdAcrossLanes q u size opcode rn rd fs
  | .simdPmull q is64 rm rn rd =>
    fastExecSimdPmull q is64 rm rn rd fs
  | .simdExt q rm imm4 rn rd =>
    fastExecSimdExt q rm imm4 rn rd fs
  | .simdTbl q rm len isTbx rn rd =>
    fastExecSimdTbl q rm len isTbx rn rd fs
  | .simdPermute q size rm opcode rn rd =>
    fastExecSimdPermute q size rm opcode rn rd fs
  | .simdThreeDiff q u size rm opcode rn rd =>
    fastExecSimdThreeDiff q u size rm opcode rn rd fs
  | .simdAddpScalar rn rd =>
    fastExecSimdAddpScalar rn rd fs
  | .simdDupScalar imm5 rn rd =>
    fastExecSimdDupScalar imm5 rn rd fs
  | .simdShlScalar shift rn rd =>
    fastExecSimdShlScalar shift rn rd fs
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    fastExecSimdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt fs
  | .simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    fastExecSimdLdSt1Multi isLoad q nregs rn postIdx rm vt fs
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    fastExecSimdLdStMulti isLoad q size selem rn postIdx rm vt fs
  | .simdLd1r q size rn postIdx rm vt =>
    fastExecSimdLd1r q size rn postIdx rm vt fs
  | _ =>
    fastEvalScalar inst fs

private theorem pureInstStep {prog : Arm64.Program} {inst : Arm64.Instr} {fs' : FastState} {s : Arm64.State}
    (hnot : inst ≠ .system false 0#16) (hag : fs'.Agrees (execInstPure inst s)) :
    ∃ s' : Arm64.State, InstStepDet prog inst s s' ∧ fs'.Agrees s' :=
  ⟨execInstPure inst s, InstStepDet.of_pure hnot, hag⟩

theorem fastEvalInst_sound {prog : Arm64.Program}
    (hsvc : prog.svc = Arm64.Syscall.standard)
    {inst : Arm64.Instr} {fs fs' : FastState} {s : Arm64.State}
    (hag : fs.Agrees s)
    (heval : fastEvalInst inst fs = some fs') :
    ∃ s' : Arm64.State, InstStepDet prog inst s s' ∧ fs'.Agrees s' := by
  cases inst with
  | addSubCarry w op rd rn rm =>
    exact pureInstStep (by nofun) (fastExecAddSubCarry_sound hag heval)
  | cas sz acq rel rs rn rt =>
    exact pureInstStep (by nofun) (fastExecCas_sound hag heval)
  | atomicRmw op sz acq rel rs rn rt =>
    exact pureInstStep (by nofun) (fastExecAtomicRmw_sound hag heval)
  | ldapr sz rn rt =>
    exact pureInstStep (by nofun) (fastExecLdapr_sound hag heval)
  | ldrLit w signed rt offset =>
    exact pureInstStep (by nofun) (fastExecLdrLit_sound hag heval)
  | ldrSimdLit sz vt offset =>
    exact pureInstStep (by nofun) (fastExecLdrSimdLit_sound hag heval)
  | hint _ =>
    injection heval with heval; subst heval
    exact pureInstStep (by nofun) (by simpa only [execInstPure] using FastState.advancePC_agrees hag)
  | prfm _ _ =>
    injection heval with heval; subst heval
    exact pureInstStep (by nofun) (by simpa only [execInstPure] using FastState.advancePC_agrees hag)
  | prfmLit _ _ =>
    injection heval with heval; subst heval
    exact pureInstStep (by nofun) (by simpa only [execInstPure] using FastState.advancePC_agrees hag)
  | aes op vd vn =>
    exact pureInstStep (by nofun) (fastExecAes_sound hag heval)
  | cryptoSha2Reg opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecCryptoSha2Reg_sound hag heval)
  | cryptoSha3Reg opcode rm rn rd =>
    exact pureInstStep (by nofun) (fastExecCryptoSha3Reg_sound hag heval)
  | cryptoSha512Reg2 rn rd =>
    exact pureInstStep (by nofun) (fastExecCryptoSha512Reg2_sound hag heval)
  | cryptoSha512Reg3 opcode rm rn rd =>
    exact pureInstStep (by nofun) (fastExecCryptoSha512Reg3_sound hag heval)
  | cryptoSha3FourReg isBcax rm ra rn rd =>
    exact pureInstStep (by nofun) (fastExecCryptoSha3FourReg_sound hag heval)
  | cryptoXar rm imm6 rn rd =>
    exact pureInstStep (by nofun) (fastExecCryptoXar_sound hag heval)
  | fmovGprVec sf ftype rmode opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecFmovGprVec_sound hag heval)
  | fpCompare ftype rm op rn opcode2 =>
    exact pureInstStep (by nofun) (fastExecFpCompare_sound hag heval)
  | simdImmShift q op immh immb opc rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdImmShift_sound hag heval)
  | simdInsDup q op imm5 imm4 rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdInsDup_sound hag heval)
  | simdThreeSame q u size rm opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdThreeSame_sound hag heval)
  | simdTwoRegMisc q u size opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdTwoRegMisc_sound hag heval)
  | simdAcrossLanes q u size opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdAcrossLanes_sound hag heval)
  | simdPmull q is64 rm rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdPmull_sound hag heval)
  | simdExt q rm imm4 rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdExt_sound hag heval)
  | simdTbl q rm len isTbx rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdTbl_sound hag heval)
  | simdPermute q size rm opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdPermute_sound hag heval)
  | simdThreeDiff q u size rm opcode rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdThreeDiff_sound hag heval)
  | simdAddpScalar rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdAddpScalar_sound hag heval)
  | simdDupScalar imm5 rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdDupScalar_sound hag heval)
  | simdShlScalar shift rn rd =>
    exact pureInstStep (by nofun) (fastExecSimdShlScalar_sound hag heval)
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact pureInstStep (by nofun) (fastExecSimdLdSt1Single_sound hag heval)
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact pureInstStep (by nofun) (fastExecSimdLdSt1Multi_sound hag heval)
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact pureInstStep (by nofun) (fastExecSimdLdStMulti_sound hag heval)
  | simdLd1r q size rn postIdx rm vt =>
    exact pureInstStep (by nofun) (fastExecSimdLd1r_sound hag heval)
  | _ =>
    exact fastEvalScalar_sound hsvc hag heval

end Symbolic.BugInjection.Proofs.CliExec.FastEval
